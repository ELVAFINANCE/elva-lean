#!/usr/bin/env bash
# Checks the proofs, and that the model still decides the same. --update writes the expected files again.
set -euo pipefail
cd "$(dirname "$0")"
lake build --wfail
mkdir -p .lake/check expected
lake env lean -DwarningAsError=true Elva.lean | tr -d '\r' > .lake/check/axioms.txt
lake env lean -DwarningAsError=true --run Vectors.lean | tr -d '\r' > .lake/check/cases.jsonl
if grep -E "sorryAx|ofReduceBool" .lake/check/axioms.txt; then echo "A proof has a gap."; exit 1; fi
if [ "${1:-}" = "--update" ]; then cp .lake/check/axioms.txt .lake/check/cases.jsonl expected/; echo "Updated. Read the difference."; exit 0; fi
diff expected/axioms.txt .lake/check/axioms.txt
diff -q expected/cases.jsonl .lake/check/cases.jsonl
echo "$(grep -c . expected/axioms.txt) theorems proved. The model decides all $(grep -c . expected/cases.jsonl) cases as expected."
