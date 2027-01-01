"""Pluggable OpenAI-compatible LLM tactic proposer hook for Lean 4.36.0 beam proof search.

Pure Python stdlib (zero external dependencies) client targeting `Qwen3.5-4B` or any
OpenAI-compatible `/v1/chat/completions` endpoint (vLLM, SGLang, Ollama, MLX).
Returns normalized candidate proof bodies ahead of deterministic symbolic beam
candidates, and falls back gracefully (`[]`) when offline or unconfigured so live
Lean v4.36.0 beam proof search always succeeds cleanly.
"""

from __future__ import annotations

import json
import os
import re
from typing import Any, Callable, Protocol, Sequence
import urllib.error
import urllib.request

from src.lean4_pro.theorem_suite import TheoremPrompt
from src.lean4_pro.verifier import strict_anti_cheat_scan


class TacticProposer(Protocol):
    """Protocol for pluggable neural or hybrid tactic proposers inside beam search."""

    def propose(
        self,
        prompt: TheoremPrompt,
        feedback_prompt_text: str,
        *,
        n_candidates: int = 3,
    ) -> list[tuple[str, str]]: ...


_CODE_BLOCK_RE = re.compile(r"```(?:lean4?|lean)?\s*(.*?)```", re.DOTALL | re.IGNORECASE)
_DEF_ASSIGN_RE = re.compile(r":=\s*(.+)$", re.DOTALL)


def extract_proof_bodies_from_llm_reply(reply: str, *, max_items: int = 4) -> list[str]:
    """Extract clean Lean 4 proof bodies (`by ...` or term proofs) from an LLM reply.

    Supports JSON arrays (`{"candidates": [...]}` / `[...]`), fenced `lean` code blocks,
    or plain single-proof replies. Pre-filters banned cheat tokens (`sorry`, `admit`,
    `native_decide`, `axiom`, `unsafe`) so wasted compiles are avoided.
    """
    raw_items: list[str] = []
    text = reply.strip()
    if not text:
        return []

    # 1. Try JSON payload `{"candidates": [...]}` or `["by omega", ...]`
    try:
        parsed = json.loads(text)
        if isinstance(parsed, dict) and isinstance(parsed.get("candidates"), list):
            raw_items.extend(str(x) for x in parsed["candidates"])
        elif isinstance(parsed, list):
            raw_items.extend(str(x) for x in parsed)
    except json.JSONDecodeError:
        pass

    # 2. Extract fenced Lean code blocks
    if not raw_items:
        blocks = _CODE_BLOCK_RE.findall(text)
        if blocks:
            raw_items.extend(blocks)
        else:
            raw_items.append(text)

    cleaned: list[str] = []
    seen: set[str] = set()
    for item in raw_items:
        cand = item.strip()
        if not cand:
            continue
        # If the model echoed `theorem foo ... := by ...`, slice after `:=`
        if re.search(r"^\s*(?:theorem|lemma)\b", cand, re.MULTILINE) and ":=" in cand:
            m = _DEF_ASSIGN_RE.search(cand)
            if m:
                cand = m.group(1).strip()
        # Strip accidental leading `:=`
        cand = re.sub(r"^:=\s*", "", cand).strip()
        if not cand or cand in seen:
            continue
        # Pre-screen against banned cheat constructs before burning a Lean compile
        cheat_kind, cheat_reasons = strict_anti_cheat_scan(cand)
        if cheat_kind is not None or cheat_reasons:
            continue
        seen.add(cand)
        cleaned.append(cand)
        if len(cleaned) >= max_items:
            break
    return cleaned


ChatTransportFn = Callable[[dict[str, Any]], str]


class OpenAICompatibleTacticProposer:
    """OpenAI-compatible `/v1/chat/completions` tactic proposer (`Qwen3.5-4B` ready).

    Works out-of-the-box with local vLLM / SGLang / Ollama / MLX servers via
    `base_url` (or `LEAN4_LLM_BASE_URL`), accepts an injectable `transport` for
    deterministic offline unit tests, and returns `[]` cleanly when offline so
    `solve_best_first_beam` falls back seamlessly to deterministic Lean 4.36.0 search.
    """

    def __init__(
        self,
        *,
        model: str = "Qwen3.5-4B",
        base_url: str | None = None,
        api_key: str | None = None,
        temperature: float = 0.2,
        timeout_sec: float = 20.0,
        transport: ChatTransportFn | None = None,
        fallback_on_error: bool = True,
    ) -> None:
        self.model = model
        self.base_url = (base_url or os.environ.get("LEAN4_LLM_BASE_URL", "")).rstrip("/")
        self.api_key = api_key if api_key is not None else os.environ.get("LEAN4_LLM_API_KEY", "")
        self.temperature = float(temperature)
        self.timeout_sec = float(timeout_sec)
        self.transport = transport
        self.fallback_on_error = fallback_on_error

    def _call_chat(self, messages: Sequence[dict[str, str]]) -> str:
        payload: dict[str, Any] = {
            "model": self.model,
            "messages": list(messages),
            "temperature": self.temperature,
        }
        if self.transport is not None:
            return self.transport(payload)
        if not self.base_url:
            raise RuntimeError("No LEAN4_LLM_BASE_URL configured")
        headers = {"Content-Type": "application/json"}
        if self.api_key:
            headers["Authorization"] = f"Bearer {self.api_key}"
        req = urllib.request.Request(
            f"{self.base_url}/chat/completions",
            data=json.dumps(payload).encode("utf-8"),
            headers=headers,
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=self.timeout_sec) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        return str(data["choices"][0]["message"]["content"])

    def propose(
        self,
        prompt: TheoremPrompt,
        feedback_prompt_text: str,
        *,
        n_candidates: int = 3,
    ) -> list[tuple[str, str]]:
        """Propose up to `n_candidates` tagged `(strategy_tag, proof_body)` Lean 4 tactics."""
        if self.transport is None and not self.base_url:
            if self.fallback_on_error:
                return []
            raise RuntimeError("OpenAICompatibleTacticProposer requires base_url or transport")

        messages = [
            {
                "role": "system",
                "content": (
                    "You are Qwen3.5-4B proving pure-Init Lean 4.36.0 theorems. "
                    f"Propose up to {n_candidates} diverse candidate proof bodies completing `:=` "
                    'as JSON {"candidates": ["by ...", ...]}. Never use sorry, admit, native_decide, axiom, or unsafe.'
                ),
            },
            {"role": "user", "content": feedback_prompt_text},
        ]
        try:
            reply = self._call_chat(messages)
        except (urllib.error.URLError, TimeoutError, OSError, RuntimeError):
            if self.fallback_on_error:
                return []
            raise

        bodies = extract_proof_bodies_from_llm_reply(reply, max_items=n_candidates)
        model_slug = re.sub(r"[^A-Za-z0-9_.-]+", "_", self.model).strip("_") or "llm"
        return [(f"llm_{model_slug}_{idx + 1}", body) for idx, body in enumerate(bodies)]
