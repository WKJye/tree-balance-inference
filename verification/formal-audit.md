# Lean verification

Lean 4.19.0 built the 14 local mathematical modules from their source in this scoped project. Their SHA-256 digests are in [the module inventory](../formalization/sources.tsv). The nine transitive external packages matched the Git revisions in the Lake lock file. The build used local copies of these external packages.

The axiom audit checked 440 theorem declarations in the project modules. It rejects user axioms and theorem dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The theorem map gives the mathematical scope of these checks. To reproduce, install the specified Lean toolchain and run `sh verify.sh` in `formalization/`. [Audit driver](../formalization/Audit.lean) · [Counts by module](formal-counts.txt)
