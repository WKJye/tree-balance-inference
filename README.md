# Conditional Tests and Error Propagation for Tree Balance under Incomplete Observation

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24727240.svg)](https://doi.org/10.5281/zenodo.24727240)

## Abstract

A balance score can vary because a rooted tree changes, because the same abundances occupy different positions, or because sampling hides part of the tree. We derive exact conditional laws for abundance placement and combine them with finite topology laws and constrained reconstruction. Even on binary trees with two adjacent leaf depths, computing an arbitrary point probability is counting-hard. For a branch-balance score on metric trees, we project joint constraints on ancestry, lengths, observed mass and hidden branches onto the true score and paired pruning error. The same construction gives confidence bounds when the input constraints have joint coverage. We propagate the resulting sets to finite-cohort contrasts, ranks and Cox fits, and derive finite-sample and pointwise asymptotic results for cell and read counts. Exact enumeration and outward bounds on synthetic examples distinguish tests of a specified sampling distribution from tests of a score-level null hypothesis.

**KJye Wang · Preprint — Version 0.1** · [Paper (PDF)](manuscript/manuscript.pdf) · [LaTeX source](manuscript/main.tex)

## Contents

- Section 2 derives placement and topology null laws, a counting-hardness result, exact finite-tree effects and conservative bounds across uncertain reconstructions.
- Section 3 links the joint constraints of one incomplete tree to the attainable full score, its error relative to a report and its difference from the paired surviving-tree score. The synthetic example yields two separated score intervals.
- Section 4 propagates subject-level feasible sets to group contrasts, rank correlations and Cox regression. It includes a finite, positive Cox effect whose sharp upper endpoint is more than sixteen times its lower endpoint.
- Section 5 gives finite-sample correction and exact variance in a two-terminal assay, pointwise regular and stationary limits, and simple versus composite-null tests on a four-node tree.

[Theorem and evidence map](verification/theorem_mapping.md) · [Verification report](verification/verification_report.md) · [Lean build and axiom audit](verification/formal-audit.md) · [Literature and priority limits](verification/literature.md) · [Provenance](verification/provenance.md)

## Reproduce

From the repository root, create a Python 3.10+ environment with the pinned Z3 package, run the finite checks and build the manuscript. The checks use Python's standard library except for the generic real-algebraic projection solver. R base graphics regenerates the figure from the enumerated rejection probabilities.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r computation/requirements.txt
sh computation/check.sh
Rscript --vanilla computation/figure.R
sh manuscript/build.sh
(cd formalization && sh verify.sh)
```

The LaTeX build supports Tectonic or pdfLaTeX with BibTeX. Lean uses the pinned toolchain and Lake manifest. The [finite transcripts and endpoint certificates](certificates/) correspond to synthetic, fully specified inputs. The coverage statements depend on the observation and exchangeability hypotheses in the manuscript.

## Cite

KJye Wang. *Conditional Tests and Error Propagation for Tree Balance under Incomplete Observation*. Preprint, version 0.1, 2026. [Citation metadata](CITATION.cff).

## Archive and rights

GitHub maintains the report and its reproducible materials. Stable editions are archived on Zenodo. Cite the version DOI for the edition used. Substantive revisions use Zenodo’s new-version feature and receive a version DOI in the same series. The paper and research documentation use CC BY 4.0 and original software uses MIT. Third-party material retains its original terms. [Full rights notice](LICENSE) · [Citation metadata](CITATION.cff)

Wang, KJye (2026). *Conditional Tests and Error Propagation for Tree Balance under Incomplete Observation* (Version 0.1). Zenodo. [Version DOI](https://doi.org/10.5281/zenodo.24727240) · [All versions](https://doi.org/10.5281/zenodo.24727239) · [Archived files](https://zenodo.org/records/24727240)
