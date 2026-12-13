#!/usr/bin/env bash
# Build the proof and replay each P5a module with warnings as errors.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
files=(KiwiLean/P5a/*.lean KiwiLean/P5a.lean)
modules=()
for f in "${files[@]}"; do
    m="${f%.lean}"
    modules+=("${m//\//.}")
done
lake build "${modules[@]}"
printf '%s\0' "${files[@]}" |
    lake env xargs -0 -P "${REPLAY_JOBS:-1}" -n 1 lean -j1 -DwarningAsError=true -Dpp.fullNames=true | tee -a "$log"
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
required = {
    "KiwiLean.P5a.CenteredWalk.sharp_upper",
    "KiwiLean.P5a.CenteredWalk.abp_upper",
    "KiwiLean.P5a.SimpleWalk.abp_lower",
    "KiwiLean.P5a.CenteredWalk.lattice_sharp",
    "KiwiLean.P5a.Renewal.spread_out_rates",
    "KiwiLean.P5a.Renewal.density_rates",
    "KiwiLean.P5a.Replay.selector",
    "KiwiLean.P5a.ClockLaw.moving_comparison",
    "KiwiLean.P5a.ClockLaw.moving_grid_variance",
    "KiwiLean.P5a.ClockLaw.maxOccupation_le_root",
    "KiwiLean.P5a.ClockLaw.fine_mean_bound",
    "KiwiLean.P5a.ClockLaw.fine_power",
    "KiwiLean.P5a.CenteredWalk.density_of_occupation",
    "KiwiLean.P5a.CenteredWalk.density_upper",
    "KiwiLean.P5a.CenteredWalk.density_of_fine",
    "KiwiLean.P5a.ClockLaw.dense_comparison",
    "KiwiLean.P5a.ClockLaw.moving_policy_code",
    "KiwiLean.P5a.DenseScan.Valid.realized_variance",
    "KiwiLean.P5a.ClockGrid.SplitErrors.adjacent_separation",
    "KiwiLean.P5a.ClockGrid.CutControl.adjacent_loss",
    "KiwiLean.P5a.SparseGrid.describe_length",
    "KiwiLean.P5a.SparseGrid.recovered_density",
    "KiwiLean.P5a.SparseGrid.selected_label",
    "KiwiLean.P5a.SparseScan.code_length_of_errors",
    "KiwiLean.P5a.ScanBudget.eventually_sum_le",
    "KiwiLean.P5a.FineBins.exists_envelope_of_density_scale",
    "KiwiLean.P5a.FineBins.Envelope.conditional",
    "KiwiLean.P5a.FineBins.exists_lis_word",
    "KiwiLean.P5a.FineBins.lis_union_clock",
    "KiwiLean.P5a.IID.maxPosition_tail",
    "KiwiLean.P5a.IID.dyadic_localization",
    "KiwiLean.P5a.ClockLaw.uniform_interval",
    "KiwiLean.P5a.ClockGrid.IntervalComparison.preliminary",
    "KiwiLean.P5a.CenteredWalk.log_cube_upper",
    "KiwiLean.P5a.SimpleWalk.probability_lower",
    "KiwiLean.P5a.SimpleWalk.ae_lower",
    "KiwiLean.P5a.CenteredWalk.probability_upper",
    "KiwiLean.P5a.CenteredWalk.ae_upper",
    "KiwiLean.P5a.ClockGrid.occupation_of_fine",
    "KiwiLean.P5a.CenteredWalk.upper_of_fine",
    "KiwiLean.P5a.ClockGrid.canonical_correction_error",
    "KiwiLean.P5a.ClockGrid.canonicalFineControl",
    "KiwiLean.P5a.DenseScan.Valid.code_length",
    "KiwiLean.P5a.DenseScan.Valid.target_records",
    "KiwiLean.P5a.PolicyCode.sparse_length",
    "KiwiLean.P5a.PolicyCode.dense_length",
    "KiwiLean.P5a.ClockLaw.moving_weight",
    "KiwiLean.P5a.MovingPieces.variance_sum_dyadic",
    "KiwiLean.P5a.MovingVariance.moving_variance",
    "KiwiLean.P5a.bernstein_code_event",
    "KiwiLean.P5a.Query.Window.keep_congr",
    "KiwiLean.P5a.Query.Window.sum_child",
    "KiwiLean.P5a.Query.unread_noise",
    "KiwiLean.P5a.Query.Regime.excess",
    "KiwiLean.P5a.Query.Regime.mean",
    "KiwiLean.P5a.Query.Regime.child_variance",
    "KiwiLean.P5a.Query.Window.allocation_integral",
    "KiwiLean.P5a.Query.Window.expected_child_scores_le_stack",
    "KiwiLean.P5a.Query.SplitComparison.localBounds",
    "KiwiLean.P5a.Forest.treeLaw_generation",
    "KiwiLean.P5a.Forest.forestLaw_graft",
    "KiwiLean.P5a.Forest.stack_law",
    "KiwiLean.P5a.Forest.scored_forest",
    "KiwiLean.P5a.Forest.split_comparison",
    "KiwiLean.P5a.Forest.sharp_lower",
    "KiwiLean.P5a.Forest.forest_cutoff",
    "KiwiLean.P5a.Forest.signedContour_same_path",
    "KiwiLean.P5a.Forest.signed_sum_mean",
    "KiwiLean.P5a.SimpleWalk.forest_comparison",
    "KiwiLean.P5a.SimpleWalk.sharp_lower",
    "KiwiLean.P5a.Unread.fresh",
    "KiwiLean.P5a.QueryPlan.reward_law",
    "KiwiLean.P5a.QueryPlan.retained_gain",
    "KiwiLean.P5a.Query.band.unique",
    "KiwiLean.P5a.Query.band.grid_reservation",
    "KiwiLean.P5a.Query.allocated_support",
    "KiwiLean.P5a.Query.Schedule.recorded",
    "KiwiLean.P5a.Query.Schedule.disjoint",
    "KiwiLean.P5a.Query.cells_card_lower",
    "KiwiLean.P5a.Query.Window.nested_gain",
    "KiwiLean.P5a.Query.Window.successful_gain",
    "KiwiLean.P5a.Query.Window.chosen_error",
    "KiwiLean.P5a.Query.Window.failure",
    "KiwiLean.P5a.Query.profile_grid_energy",
    "KiwiLean.P5a.Query.allocatedDensity_energy",
    "KiwiLean.P5a.Forest.Realized.score_le",
    "KiwiLean.P5a.Forest.score_allocate",
    "KiwiLean.P5a.stopped_endpoint_tail",
    "KiwiLean.P5a.stopped_tent_failure",
    "KiwiLean.P5a.exists_lis_clock_bound",
    "KiwiLean.P5a.ordered_blockClock_le_occupation",
    "KiwiLean.P5a.maxOccupation_localized",
    "KiwiLean.P5a.IID.reach_add",
    "KiwiLean.P5a.IID.lower_tail",
    "KiwiLean.P5a.IID.upper_tail",
    "KiwiLean.P5a.IID.reverse_markov",
    "KiwiLean.P5a.IID.tight",
    "KiwiLean.P5a.IID.sqrt_le_mean",
    "KiwiLean.P5a.IID.mean_upper_tail",
    "KiwiLean.P5a.IID.mean_lower_tail",
    "KiwiLean.P5a.IID.ae_mean_comparison",
    "KiwiLean.P5a.IID.ae_log_power",
    "KiwiLean.P5a.IID.ae_of_sharp_mean",
    "KiwiLean.P5a.sum_clock_le",
    "KiwiLean.P5a.exists_clock_scale",
    "KiwiLean.P5a.integral_weighted_clockNoise_sub_sq_le",
    "KiwiLean.P5a.simultaneous_bernstein_polynomial",
    "KiwiLean.P5a.clockComparison_tail",
    "KiwiLean.P5a.mean_clock_imbalance",
    "KiwiLean.P5a.upper_of_tree",
    "KiwiLean.P5a.tree_comparison_sum",
    "KiwiLean.P5a.refinement_sum",
    "KiwiLean.P5a.generation_log_mgf_le",
    "KiwiLean.P5a.offspring_band_gain",
    "KiwiLean.P5a.offspring_weighted_mgf",
    "KiwiLean.P5a.forest_split_drift",
    "KiwiLean.P5a.query_split_drift",
    "KiwiLean.P5a.Iteration.LocalBounds.lower",
    "KiwiLean.P5a.Iteration.LocalBounds.tail",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, report in reports:
    extra = {x.strip() for x in report.split(",") if x.strip()} - allowed
    if extra:
        raise SystemExit(f"{name} uses unexpected axioms {sorted(extra)}")
    required.discard(name)
if required:
    raise SystemExit(f"Missing axiom reports for {sorted(required)}")
print("P5a checked using only the standard axioms")
PY
