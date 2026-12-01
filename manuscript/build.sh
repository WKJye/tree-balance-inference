#!/bin/sh
set -eu
cd "$(dirname "$0")"
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
if command -v tectonic >/dev/null 2>&1; then
    tectonic --outdir "$build_dir" main.tex
else
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$build_dir" main.tex
    BIBINPUTS="$PWD:" bibtex "$build_dir/main"
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$build_dir" main.tex
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$build_dir" main.tex
fi
cp "$build_dir/main.pdf" manuscript.pdf
