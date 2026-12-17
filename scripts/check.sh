#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-6}"
lake build --wfail
log=$(mktemp)
trap 'rm -f -- "$log"' EXIT
lake env lean -DautoImplicit=false -DwarningAsError=true Verify.lean | tee "$log"

python3 -IB - "$log" <<'PY'
from pathlib import Path
import re
import sys

expected = re.findall(r"^#print axioms KUnitProphet\.([\w.]+)$",
                      Path("Verify.lean").read_text(), re.M)
required = {"joint", "play", "reward", "online", "topK", "prophet", "Gate.policy",
            "Gate.reward", "countMean", "capped", "acceptance", "poissonCap", "gamma"}
required.update({
    "reward_le_online",
    "Gate.reward_le_online",
    "online_le_prophet",
    "online_of_capacity",
    "Poisson.tangent",
    "poissonCap_self",
    "poissonCap_le_capped",
    "mean_le_of_capped",
    "extra_trial",
    "equal_bound",
})
required.update({
    "hist_shape",
    "slope",
    "Exchange.pair",
    "equalize",
    "calibration",
    "calibration_gamma",
})
required.update({
    "uniform_order",
    "Gate.bucketReward",
    "Gate.sort_sample",
    "Gate.sorted_dates",
})
required.update({
    "joint_marked",
    "byDate_order",
    "play_scheduled",
    "prefixPay_eq",
    "rank_average",
    "integral_vacancy",
    "joint_focal",
    "focal_reach",
    "scheduled_reward",
})
required.update({
    "takeAll_reward",
    "sweep",
    "anchor_exists",
    "acceptance_erase",
    "Anchor.rank_erase",
    "prophet_le_envelope",
    "static_reward",
    "static_cutoff",
    "static_gate",
    "static_bound",
})
required.update({
    "factorialMoment",
    "fm_step",
    "triple_le_overflow",
    "overflow_two_lower",
    "count_switch",
    "collision_two",
    "one_hit",
    "late_reach",
    "capped_mix",
    "prophet_components",
    "Two.gamma_bounds",
    "Two.poisson_upper_point",
    "Two.combined_reach",
    "Two.floor_cost",
    "Two.premium_cost",
    "Two.margin",
    "Anchor.two_lower",
    "Two.high_exists",
    "Two.High.offline",
    "Two.High.combine",
    "twoGate_reward",
    "Two.delayed_exists",
    "Two.Delayed.late_bound",
    "Two.Delayed.payoff",
    "two_slot_gate",
    "two_slot",
})
required.update({
    "gap_scaled",
    "gamma_half",
    "Anchor.of_loose",
    "Anchor.upper_overflow",
    "Anchor.supply_lower",
    "Anchor.short_upper",
    "Anchor.low_overflow",
    "variance",
    "count_tail",
    "thinning_gain",
    "Anchor.trim_exists",
    "Anchor.Trim.intermediate",
    "Anchor.Trim.rank_gain",
    "Anchor.large_upper",
})
required.update({
    "Anchor.roomy_prob",
    "Anchor.pool_exists",
    "late_loss",
    "Anchor.Pool.short_reward",
    "Anchor.short_lower",
    "gain_cases",
    "short_gain",
})
required.update({
    "joint_refresh",
    "joint_pair",
    "Anchor.Pool.coin_identity",
    "Anchor.Pool.mark_play",
    "Anchor.Pool.mark_reward",
    "Anchor.Pool.closed_reward",
    "pick_at",
    "picked_of_slack",
    "safe_room",
    "displacement",
    "rare_displacement",
    "calendar_exchange",
    "exchange_loss",
    "Anchor.Pool.ledger",
    "Reserve.bucket_gap",
    "Reserve.gate",
    "Reserve.joint_hits",
})
required.update({
    "draw_univ",
    "Bellman.mix",
    "Bellman.eval",
    "Bellman.value",
    "Bellman.optimal",
    "Bellman.optimal_eval",
    "bellman",
    "eval_le_bellman",
    "draw_eval",
    "reward_eq_eval",
    "online_eq_bellman",
    "General.Instance",
    "General.prophet",
    "General.mean",
    "General.reward",
    "General.online",
    "General.integrable_offer",
    "General.BorelHistory",
    "General.Admissible",
    "General.optimal_admissible",
    "General.measurable_eval",
    "General.measurable_step",
    "General.eval_le_value",
    "General.reward_le_online",
    "General.optimal_reward",
    "General.online_eq_sSup",
    "General.joint_eq",
    "General.embed",
    "General.prophet_embed",
    "General.reward_embed",
    "General.online_embed",
    "General.roundDown",
    "General.roundDown_mono",
    "General.roundDown_tendsto",
    "General.limit_prophet",
    "General.rounded_finite",
    "General.rounded_prophet",
    "General.rounded_bellman",
    "General.rounded_online",
    "transfer",
    "General.limit_bellman",
    "General.limit_online",
    "General.online_le_prophet",
    "General.online_of_capacity",
    "static_bound_general",
    "strict_gain_general",
    "two_slot_general",
})
required.update({
    "Direct.thin_count",
    "Direct.prefix_shortage",
    "Direct.count_weight",
    "Direct.count_cauchy",
    "Direct.spare_square",
    "Direct.shortage_prob",
    "Direct.room_picked",
    "Direct.pass_bound",
    "Direct.tag_pass",
})
required.update({
    "Direct.displacement",
    "Direct.ratio",
    "Direct.loss_count",
    "Direct.tag_loss",
    "Direct.ledger",
    "Direct.condition_ticket",
    "Direct.two_tag",
    "Direct.late_pairs",
    "Direct.price_charge",
    "Direct.earn_label",
    "Direct.reserve_payoff",
})
required.update({
    "Direct.single_tail",
    "Direct.replay",
    "Direct.column",
    "Direct.row_scheme",
    "Direct.small_scheme",
    "Direct.chernoff",
    "Direct.exp_tilt",
    "Direct.exp_cut",
    "Direct.tilt_bound",
    "Direct.moving_gap",
    "Direct.large_tail",
    "Direct.large_margin",
    "Direct.large_scheme",
})
required.update({
    "Poisson.lower_sum",
    "Poisson.lower_slope",
    "Direct.lower_half",
    "Direct.scaled_le_lower",
    "Direct.gamma_mono",
    "Direct.eta_step",
    "Direct.gamma_bound",
    "Direct.eta_bound",
    "Direct.eta_large",
    "Direct.scalar",
    "Direct.mass_peak",
    "Direct.chord_tail",
    "Direct.chord",
    "Direct.acceptance_gain",
    "Direct.excess_square",
    "Direct.overflow_prob",
    "Direct.rank_control",
    "Direct.cap_drop",
    "Direct.narrow_of_short",
    "Direct.free_lower",
    "Direct.demand",
    "Direct.free_upper",
    "Direct.cheap_overflow",
    "Direct.high_overflow",
    "Direct.veto_supply",
    "Direct.filler_supply",
    "Direct.filler_pool",
    "Direct.floor_cases",
    "Direct.scheme_exists",
    "Direct.reserve_case",
    "Direct.veto_exists",
    "Direct.Veto.loss_mem",
    "Direct.Veto.premium_loss",
    "Direct.Veto.payoff",
    "Direct.veto_case",
    "Direct.factor_le_one",
    "direct_gate",
    "direct_gain",
    "direct_gain_general",
})
required.update({
    "General.resample",
    "General.integral_resample",
    "first_draw",
    "General.measurable_play",
    "General.integrable_play",
    "General.integrable_draw",
    "General.draw_eval_pi",
    "General.reward_eq_pi",
    "General.reward_eq_uniform_integral",
    "General.online_eq_optimal_pi",
    "General.online_eq_pi",
})
required.update({
    "TwoSlotExample.mass",
    "TwoSlotExample.benchmark_pos",
    "TwoSlotExample.exact_ratio",
    "TwoSlotExample.Layer.draw",
    "TwoSlotExample.Layer.top_cons",
    "TwoSlotExample.Layer.layer",
    "TwoSlotExample.Layer.pathwise",
    "TwoSlotExample.Layer.shortage_two",
    "TwoSlotExample.Layer.draw_deficit",
    "TwoSlotExample.Layer.draw_capped_hits",
    "TwoSlotExample.Layer.draw_area",
    "TwoSlotExample.Layer.prophet_exact",
    "TwoSlotExample.Layer.perLabel",
    "TwoSlotExample.Layer.all_rows",
    "TwoSlotExample.Layer.order_exact",
    "TwoSlotExample.Layer.ordinary_position",
    "TwoSlotExample.Layer.sure_position",
    "TwoSlotExample.Layer.labeled_strict",
    "TwoSlotExample.Layer.below_8315",
    "TwoSlotExample.Layer.ordinary",
    "TwoSlotExample.Layer.ordinary_mean",
    "TwoSlotExample.Layer.game",
    "TwoSlotExample.Layer.payout_mean",
    "TwoSlotExample.Layer.bellman_perLabel",
    "TwoSlotExample.Layer.online_game",
    "TwoSlotExample.Layer.topK_eq_top",
    "TwoSlotExample.Layer.joint_draw",
    "TwoSlotExample.Layer.prophet_game",
    "TwoSlotExample.witness",
    "TwoSlotExample.exampleLaw",
    "TwoSlotExample.online_exact",
    "TwoSlotExample.prophet_exact",
    "TwoSlotExample.game_ratio",
    "two_slot_example_bound",
    "two_slot_example_bound_general",
    "two_slot_example_below_8315",
})
required.update({
    "twoSlotRatios",
    "twoSlotConstant",
    "General.twoSlotRatios",
    "General.twoSlotConstant",
    "twoSlotRatios_nonempty",
    "twoSlotRatios_bddBelow",
    "General.twoSlotRatios_nonempty",
    "General.twoSlotRatios_bddBelow",
    "two_slot_constant_bounds",
    "two_slot_constant_bounds_general",
    "two_slot_constant_eq_general",
})
required.update({
    "IID.rates",
    "IID.point",
    "IID.duration",
    "IID.select",
    "IID.unit",
    "IID.update",
    "IID.rows",
    "IID.score",
    "IID.test",
    "IID.cells",
    "IID.check",
    "IID.batch",
    "IID.verified",
    "IID.checks",
    "IID.cap",
    "IID.slope",
    "IID.tangent",
    "IID.spread",
    "IID.two",
    "IID.Mixer",
    "IID.ask",
    "IID.result",
    "IID.Supported",
    "IID.all_layers",
    "IID.excess",
    "IID.values",
    "IID.first",
    "IID.both",
    "IID.excess_nn",
    "IID.excess_anti",
    "IID.step_one",
    "IID.step_two",
    "IID.first_mono",
    "IID.diff_mono",
    "IID.online_eq",
    "IID.interp",
    "IID.at_nat",
    "IID.backward",
    "IID.hit",
    "IID.hit_mem",
    "IID.widths",
    "IID.partition",
    "IID.probAt",
    "IID.probAt_mem",
    "IID.layer_bound",
    "IID.layer_cost",
    "IID.aggregate",
    "IID.leftRow",
    "IID.rightRow",
    "IID.emptyRow",
    "IID.stage",
    "IID.size",
    "IID.advances",
    "IID.clipped",
    "IID.first_row",
    "IID.second_row",
    "IID.price",
    "IID.weighted",
    "IID.plot",
    "IID.span",
    "IID.finish",
    "IID.margin_nn",
    "IID.advance",
    "iid_two_slot",
    "iid_two_slot_general",
    "General.iidTwoSlotRatios",
    "General.iidTwoSlotConstant",
    "General.iidTwoSlotRatios_nonempty",
    "General.iidTwoSlotRatios_bddBelow",
    "iid_two_slot_constant_lower",
    "two_slot_separation",
})
if missing := required - set(expected):
    sys.exit(f"Missing checks for {sorted(missing)}")
if len(expected) != len(set(expected)):
    sys.exit("Duplicate declarations in Verify.lean")

axiom = r"(?:propext|Classical\.choice|Quot\.sound)"
allowed = rf"depends on axioms:\s*\[\s*{axiom}(?:\s*,\s*{axiom})*\s*\]"
report = rf"'KUnitProphet\.([\w.]+)'\s+(?:{allowed}|does not depend on any axioms)"
names = []
for entry in re.split(r"\n(?=')", Path(sys.argv[1]).read_text().strip()):
    match = re.fullmatch(report, entry.strip())
    if not match:
        sys.exit(f"Invalid axiom report: {entry!r}")
    names.append(match[1])
if sorted(names) != sorted(expected):
    sys.exit(f"Expected one report per audited declaration, got {names}")

# Check each declaration cited in the paper against the actual axiom reports.
tex = Path("paper/kunit-prophet-secretary.tex").read_text()
body = re.sub(r"(?<!\\)%[^\n]*", "", tex)
table = next((t for t in re.findall(r"\\begin\{table\}(.*?)\\end\{table\}", body, re.S)
              if r"\label{tab:lean}" in t), None)
if table is None:
    sys.exit("Missing Lean verification table")

def citations(source):
    return {n.replace(r"\_", "_") for n in re.findall(r"\\lean\s*\{([^}]*)\}", source)}

cited = citations(body)
if extra := cited - set(names):
    sys.exit(f"Paper cites unaudited declarations: {sorted(extra)}")
headlines = {
    "General.reward_eq_pi", "General.online_eq_pi", "General.online_eq_optimal_pi", "transfer",
    "static_cutoff", "static_bound", "static_bound_general",
    "direct_gate", "direct_gain", "direct_gain_general", "strict_gain_general",
    "two_slot_gate", "two_slot", "two_slot_general",
    "two_slot_example_bound", "two_slot_example_bound_general", "two_slot_example_below_8315", "TwoSlotExample.exact_ratio",
    "twoSlotConstant", "General.twoSlotConstant",
    "two_slot_constant_bounds", "two_slot_constant_bounds_general",
    "two_slot_constant_eq_general", "Two.gamma_bounds",
    "iid_two_slot",
    "iid_two_slot_general",
    "General.iidTwoSlotRatios",
    "General.iidTwoSlotConstant",
    "General.iidTwoSlotRatios_nonempty",
    "General.iidTwoSlotRatios_bddBelow",
    "iid_two_slot_constant_lower",
    "two_slot_separation",
}
if missing := headlines - citations(table):
    sys.exit(f"Verification table omits declarations: {sorted(missing)}")
print(f"Checked {len(cited)} declarations cited in the paper.")

bad = re.compile(r"\b(sorry|admit|native_decide|axiom)\b", re.M)
sources = [Path("KUnitProphet.lean"), Path("Verify.lean"), *Path("KUnitProphet").rglob("*.lean")]
for source in sources:
    text = re.sub(r"/-.*?-/|--[^\n]*", "", source.read_text(), flags=re.S)
    if bad.search(text):
        sys.exit(f"Forbidden construct in {source}")
print(f"Verified {len(names)} axiom reports.")
PY
