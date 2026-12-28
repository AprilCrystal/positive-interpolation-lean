#!/usr/bin/env bash
# Run after lake build with "lake env bash scripts/replay.sh".
# A fresh environment per module avoids collisions between private names.
set -euo pipefail
cd "$(dirname "$0")/.."
modules=()
for src in PositiveInterpolation/*.lean; do
  mod=${src%.lean}
  modules+=("${mod//\//.}")
done
printf '%s\n' "${modules[@]}" |
  xargs -n 1 -P "${JOBS:-1}" lean --run scripts/Replay.lean
