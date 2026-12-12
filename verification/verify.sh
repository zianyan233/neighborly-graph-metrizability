#!/usr/bin/env bash
# Fetch/build the locked Lake dependencies once before running.
set -euo pipefail
cd -- "$(dirname -- "$0")/../lean"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
rev=$(git -C .lake/packages/mathlib rev-parse HEAD)
test "$rev" = "0df444a360eaa60ab8c11dca51a86af692955474"
lean --version | grep -F 'version 4.33.1'
b=$(mktemp -d)
trap 'rm -r -- "$b"' EXIT
export LEAN_PATH="$b:${LEAN_PATH:-}"
for f in Ledger Routes Literal Triangles Grammar Sparse Clique SharpStructure SharpTier SharpCharts SharpDense; do
    echo "Checking $f"
    lean -j2 -DwarningAsError=true -o "$b/$f.olean" "$f.lean" > "$b/$f.log" || { cat "$b/$f.log"; exit 1; }
    cat "$b/$f.log"
done
python3 -B - "$b" <<'PY'
import re,sys
from pathlib import Path
expected={"propext","Classical.choice","Quot.sound"}
seen=set()
for logfile in sorted(Path(sys.argv[1]).glob("*.log")):
    src=Path(logfile.stem+".lean").read_text()
    declarations=re.findall(r"^theorem (\S+)",src,re.M)
    checks=re.findall(r"^#print axioms (\S+)",src,re.M)
    results=logfile.read_text().splitlines()
    if sorted(declarations)!=sorted(checks) or len(checks)!=len(results):
        raise SystemExit("Proof coverage or diagnostic mismatch in "+logfile.name)
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|opaque)\b",src):
        raise SystemExit("Unexpected proof token in "+logfile.name)
    for key,row in zip(checks,results):
        sub="Sharp." if logfile.stem in ("SharpTier","SharpCharts","SharpDense") else ""
        full="Neighborly."+sub+key
        if row=="'"+full+"' does not depend on any axioms" and full not in seen:
            seen.add(full)
            continue
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",row)
        if not m or m[1]!=full or full in seen or not set(m[2].split(", "))<=expected:
            raise SystemExit("Axiom mismatch: "+row)
        seen.add(full)
if len(seen)!=149:
    raise SystemExit("Unexpected theorem count")
print("Named theorems checked:",len(seen))
PY
cd ../verification
python3 -B verify.py
python3 -B sharp_check.py
python3 -B trilevel.py
python3 -B check_charts.py
