#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

PYTHON_BIN="${PYTHON_BIN:-python3}"

# Make sure elan Lean 4.36.0 toolchain is on PATH when installed locally
if [ -d "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin" ]; then
    export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$HOME/.elan/bin:$PATH"
elif [ -d "$HOME/.elan/bin" ]; then
    export PATH="$HOME/.elan/bin:$PATH"
fi

echo "=== Track 6.3 Lean 4.36.0 Formal Proving Verification ==="
echo "Root: $ROOT_DIR"
"$PYTHON_BIN" --version
if command -v lean >/dev/null 2>&1; then
    lean --version | head -n 1
else
    echo "NOTE: live Lean 4 binary not found; static tests will run and live-Lean tests will skip cleanly."
fi

echo "--- [1/4] Hygiene gate (no local home paths, no AppleDouble ._*) ---"
"$PYTHON_BIN" - <<'PY'
from pathlib import Path
import re
import sys

root = Path(".")
home_re = re.compile(r"/" + r"Users/[A-Za-z0-9._-]+/")
bad_paths = []
apple_junk = []
for p in root.rglob("*"):
    rel = p.relative_to(root)
    if any(part in {".git", "__pycache__", ".pytest_cache", "dist", "build", "release"} for part in rel.parts):
        continue
    if p.name.startswith("._"):
        apple_junk.append(str(rel))
    if p.is_file() and p.suffix in {".py", ".md", ".sh", ".toml", ".json", ".txt", ".svg"}:
        txt = p.read_text(encoding="utf-8", errors="ignore")
        if home_re.search(txt):
            bad_paths.append(str(rel))

if apple_junk:
    print("FAIL: AppleDouble junk found:", apple_junk, file=sys.stderr)
    sys.exit(1)
if bad_paths:
    print("FAIL: Local home path found:", bad_paths, file=sys.stderr)
    sys.exit(1)
print("Hygiene OK: 0 AppleDouble, 0 local home paths.")
PY

echo "--- [2/4] Pytest suite ---"
PYTHONPATH=. "$PYTHON_BIN" -m pytest -q

echo "--- [3/4] Benchmark ablation CLI (clean tmp output) ---"
TMP_OUT="$(mktemp -d)"
trap 'rm -rf "$TMP_OUT"' EXIT
PYTHONPATH=. "$PYTHON_BIN" benchmarks/run_repair_ablation.py
if command -v lean >/dev/null 2>&1; then
    PYTHONPATH=. "$PYTHON_BIN" benchmarks/run_lean4_pro_ablation.py --suite 85 --workers 4 --export-dir "$TMP_OUT/exports" --json-out "$TMP_OUT/report.json" --svg-out "$TMP_OUT/telemetry.svg"
else
    echo "Skipping live 85-theorem Lean 4 ablation (lean binary not installed in this environment)."
fi

echo "--- [4/4] Optional gitleaks check ---"
if command -v gitleaks >/dev/null 2>&1; then
    gitleaks detect --no-git --redact --source "$ROOT_DIR"
else
    echo "gitleaks not installed in this environment; skipping optional check."
fi

echo "=== ALL TRACK 6.3 LEAN 4 CHECKS PASSED ==="
