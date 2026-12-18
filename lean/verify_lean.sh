#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

export PATH="$HOME/.elan/bin:$PATH"
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export LEAN_NUM_THREADS=1

RUN_PREFIX=""
if command -v taskset >/dev/null 2>&1; then
  RUN_PREFIX="taskset -c 0"
fi

echo "=== Lean Toolchain ==="
$RUN_PREFIX lean --version

echo "=== Static Scan & Theorem Count ==="
python3 -B - << 'PY'
import re, sys
from pathlib import Path

root = Path(".")
pat = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b")
tpat = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(private\s+)?(theorem|lemma)\s+")
total_thm = pub_thm = 0
forb = []
files = sorted((root / "SortNet").glob("*.lean")) + [root / "SortNet.lean"]
for lf in files:
    for i, ln in enumerate(lf.read_text().splitlines(), 1):
        if "#print axioms" not in ln and pat.search(ln):
            forb.append(f"{lf}:{i}:{ln.strip()}")
        m = tpat.match(ln)
        if m:
            total_thm += 1
            if not m.group(1):
                pub_thm += 1
print(f"files={len(files)} total_theorems={total_thm} public_theorems={pub_thm} forbidden_hits={len(forb)}")
if forb:
    for f in forb[:20]:
        print("FORBIDDEN:", f)
    sys.exit(1)
PY

echo "=== Single-Core Lake Build ==="
$RUN_PREFIX lake build

MODULES=(
  "SortNet.Defs"
  "SortNet.ZeroOne"
  "SortNet.LowerBounds"
  "SortNet.Verify"
  "SortNet.Structural"
  "SortNet.Reachability"
  "SortNet.CertifiedBounds"
  "SortNet.GrandBounds"
  "SortNet.CodishSoundness"
  "SortNet.InterleavedSym"
  "SortNet.R08ExactDepth"
  "SortNet"
)

echo "=== Sequential Kernel Verification (lake env leanchecker -v, ${#MODULES[@]} modules) ==="
passed=0
for mod in "${MODULES[@]}"; do
  echo "[leanchecker] checking $mod ..."
  $RUN_PREFIX lake env leanchecker -v "$mod"
  passed=$((passed + 1))
  echo "[leanchecker] PASS $mod ($passed/${#MODULES[@]})"
done

echo "=== Axiom Audit (SortNet/Audit.lean) ==="
AUDIT_OUT="$($RUN_PREFIX lake env lean -j 1 SortNet/Audit.lean)"
python3 -B - << 'PY' "$AUDIT_OUT"
import re, sys

out = sys.argv[1]
std = {"propext", "Classical.choice", "Quot.sound"}
norm = re.sub(r"\n(?!')", " ", out.strip())
checked = 0
bad = []
for ln in norm.splitlines():
    s = ln.strip()
    if not s:
        continue
    m1 = re.match(r"^'([^']+)' does not depend on any axioms$", s)
    m2 = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", s)
    if m1:
        checked += 1
    elif m2:
        checked += 1
        extra = {x.strip() for x in m2.group(2).split(",") if x.strip()} - std
        if extra:
            bad.append(f"{m2.group(1)}: {sorted(extra)}")
    else:
        bad.append(f"UNPARSED: {s[:100]}")

print(f"axioms_theorems_checked={checked} nonstandard={len(bad)}")
if bad or checked == 0:
    for b in bad[:20]:
        print("BAD_AXIOM:", b)
    sys.exit(1)
print("ALL_AXIOMS_STANDARD: {propext, Classical.choice, Quot.sound}")
PY

echo "=== LEAN_VERIFY_PASS (12/12 leanchecker + axioms standard) ==="
