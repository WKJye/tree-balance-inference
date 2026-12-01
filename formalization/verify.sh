#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake exe cache get
tail -n +2 sources.tsv | cut -f1 | while IFS= read -r module; do
  lake build "+$module"
done
lake build
lake env lean ./Audit.lean
