#!/usr/bin/env bash
# Checks the proofs, and that the models still decide the same. --update writes the expected files again.
set -euo pipefail
cd "$(dirname "$0")"
lake build --wfail
mkdir -p .lake/check expected
run() { lake env lean -DwarningAsError=true "$@" | tr -d '\r'; }
run Elva.lean > .lake/check/axioms.txt
run Reader.lean > .lake/check/reader-axioms.txt
run Transcript.lean > .lake/check/transcript-axioms.txt
run --run Vectors.lean > .lake/check/cases.jsonl
run --run ReaderVectors.lean > .lake/check/reader-cases.jsonl
run --run TranscriptVectors.lean > .lake/check/transcript-cases.jsonl
if grep -E "sorryAx|ofReduceBool" .lake/check/*axioms.txt; then echo "A proof has a gap."; exit 1; fi
if [ "${1:-}" = "--update" ]; then cp .lake/check/*axioms.txt .lake/check/*cases.jsonl expected/; echo "Updated. Read the difference."; exit 0; fi
for f in axioms.txt reader-axioms.txt transcript-axioms.txt; do diff "expected/$f" ".lake/check/$f"; done
for f in cases.jsonl reader-cases.jsonl transcript-cases.jsonl; do diff -q "expected/$f" ".lake/check/$f"; done
echo "Settling an order: $(grep -c . expected/axioms.txt) theorems proved, all $(grep -c . expected/cases.jsonl) cases as expected."
echo "Reading a transaction: $(grep -c . expected/reader-axioms.txt) theorems proved, all $(grep -c . expected/reader-cases.jsonl) messages as expected."
echo "Splitting any transaction: $(grep -c . expected/transcript-axioms.txt) theorems proved, all $(grep -c . expected/transcript-cases.jsonl) messages as expected."
