# Verification report

All finite checks described here were run from the release directory. The [Lean report](formal-audit.md) documents 14 project modules built with Lean 4.19.0 and an axiom audit of 440 theorem declarations. The [mapping](theorem_mapping.md) records partial coverage of the projection, rank and inference results.

| Scope | Actual computation |
| --- | --- |
| Placement | 36 stratified depth laws, six tree models at two precisions, and 89 subset-sum counts. Four positive-ancestor resolutions times 720 assignments gave four exact upper tails of 1/720 and a common certified upper bound of 1/240. |
| Tree distributions and robust calibration | 16 exact PMFs and their moments checked by independent enumeration of 12,424 labelled PDA trees and 62,320 Yule histories. Fifty-nine profile-constraint sets made 14,955 tree/observation comparisons. The separate conditioning program checked 544 complete-tree analyses and 32 partial-tree/model/direction/reference cases. Seven-leaf powers use the specified tilts and group orbits. |
| Joint parameters | The fork/chain program recomputed four binomial inversions, the shape-specific score and pruning intervals and 54 independent three-point checks. The general projection checker passed 90 exact score/error cases and identified an infeasible mass constraint. Z3 version 4.13.3.0 returned certified endpoint enclosures with tolerance 1/128 for all three targets in the supplied JSON. |
| Cohorts | 40 independent weak-order cases, flat/separated/tied Cox fits and the interior coefficient extremum. The five-subject JSON contains explicit rank witnesses and coefficient bounds. The eight-subject script checked 70 group assignments and the 27/700 corrected tail. |
| Sampling | Exact finite joint enumeration of 2,925 cell outcomes and 2,197 read outcomes; derivatives and bias checks for the general metric score; enumeration of 25 two-terminal binomial outcomes per generating parameter and all composite-null calibration probabilities in the synthetic star. |

The [certificates directory](../certificates/) contains the output for each run. The quantitative Cox bounds use rational arithmetic with outward enclosures for decimal exponentials. The fork/chain program bounds continuous rectangles with Bernstein polynomials and displays rounded summaries. Point-null score rankings in the four-node comparison use the stated 12-decimal tie convention. Enumerated finite examples do not establish calibration for a different data-generating model.

Tectonic ran LaTeX and BibTeX to convergence. Its final log showed no unresolved citations or cross-references, overfull boxes or missing glyphs. The 10-page PDF and Figure 1 were rendered and visually inspected. The true-score, reported-error and paired-pruning-error targets were checked as separate quantities. Remaining open questions and human review needs are recorded in the final section of the manuscript.
