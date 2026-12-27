#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
report=$(lake env lean Audit.lean) || { echo "$report"; exit 1; }
echo "$report"

# Keep the list of declarations in Audit.lean only. Fail if a declaration
# has a nonstandard dependency, including sorryAx, or no audit ran.
mapfile -t names < <(sed -n 's/^#print axioms //p' Audit.lean)
(( ${#names[@]} > 0 ))
for name in "${names[@]}"; do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$report" || {
    echo "Unexpected or missing axiom report for $name" >&2
    exit 1
  }
done
