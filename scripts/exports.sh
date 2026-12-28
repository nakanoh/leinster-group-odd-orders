#!/usr/bin/env bash
# Run in the project root after the build, via lake env bash scripts/exports.sh.
# Only the project built by the caller is appropriate for this supplementary
# local test. It does not establish the sandboxed Palomar result.
set -euo pipefail
temporary=$(mktemp -d)
trap 'rm -rf -- "$temporary"' EXIT
mapfile -t declarations < <(python3 -c 'import json
c=json.load(open("comparator.json"))
print(*c["theorem_names"],*c["permitted_axioms"],sep="\n")')
targets=(Quot Quot.mk Quot.lift Quot.ind "${declarations[@]}" Nat.add Nat.sub Nat.mul
  Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor
  Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String
  String.mk Char optParam autoParam semiOutParam outParam)
for module in Challenge Solution; do
  echo "Exporting $module"
  leanexport "$module" -- "${targets[@]}" > "$temporary/$module.jsonl"
  (cd "$temporary" && sha256sum "$module.jsonl" && wc -c "$module.jsonl")
done
echo "Comparing locally produced exports without bubblewrap"
lake comparator --challenge-from-export "$temporary/Challenge.jsonl" \
  --solution-from-export "$temporary/Solution.jsonl" --inadvisably-no-sandbox
echo "Local export comparison and default kernel accepted"
echo "Independent check of the solution export"
con-ron "$temporary/Solution.jsonl"
echo "con-ron accepted"
python3 - "$temporary" <<'PY'
import sys, json
from pathlib import Path
d = Path(sys.argv[1])
(d/'nanoda.json').write_text(json.dumps(dict(use_stdin=False, export_file_path=str(d/'Solution.jsonl'),
    permitted_axioms=json.load(open('comparator.json'))['permitted_axioms'],
    unpermitted_axiom_hard_error=True, num_threads=2, nat_extension=True, string_extension=True)))
PY
echo "NanoDa check of the same solution export"
nanoda_bin "$temporary/nanoda.json"
echo "NanoDa accepted"
