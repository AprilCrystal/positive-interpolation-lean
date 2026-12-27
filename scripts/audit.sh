#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
report=$(lake env lean Audit.lean) || { echo "$report"; exit 1; }
echo "$report"
for name in Nodes.of_unit_intervals positive_majorant Strip.Control.jets Strip.Control.estimate Window.tail_scale Window.keep_scale Window.support_step Window.Family.packets Window.cut_bounds Strip.Fast.jet_eq Strip.Input.estimate Window.Contours.support; do
  grep -Fq "'PositiveInterpolation.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$report"
done
