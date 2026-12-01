#!/bin/sh
set -eu
cd "$(dirname "$0")"
for script in E04/verify_assignment.py E04/verify_conditioning.py E04/verify_topology_null.py E04/power_study.py E07-3/verify_joint.py E07-3/verify_projection.py E07-4/verify_cohort_bounds.py E07-4/joint_cohort_example.py E07-5/regular_estimation.py E07-5/two_leaf_coverage.py E07-5/compare_assays.py E07-5/score_hypotheses.py; do
    echo "$script"
    python3 -B "$script"
done
python3 -B E04/robust_clones.py --self-test
python3 -B E07-4/cohort_bounds.py --bracket 0 25
for target in score pruning_error reported_error; do
    python3 -B E07-3/generic_projection.py E07-3/finite_candidates.json --target "$target" --tolerance 1/128 --timeout-ms 12000
done
