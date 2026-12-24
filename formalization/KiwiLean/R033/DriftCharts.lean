import KiwiLean.R033.DriftBarrier
import KiwiLean.R033.PositiveDriftUnit
/-! The two nonoscillating directions cost only a fixed factor for
positive drift, uniformly over degrees; reversal is by the actual iid
product law, not by an unjustified independence of the two ends. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal ProbabilityTheory
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}
def favorable (d:ℝ):Set (ℕ→ℝ):={v|∀n,0<pref (fun i=>d-v i) (n+1)}
theorem favorable_meas (d:ℝ):MeasurableSet (favorable d):=by
  have E:favorable d=⋂n:ℕ,{v:ℕ→ℝ|0<pref (fun i=>d-v i) (n+1)}:=by ext;simp [favorable]
  rw [E];apply MeasurableSet.iInter;intro n
  apply measurableSet_lt measurable_const
  unfold pref;fun_prop

def driftMass (μ:Measure Ω) (a:ℕ→Ω→ℝ) (d:ℝ):ℝ:=
  μ.real ((fun ω i=>a i ω) ⁻¹' favorable d)
theorem driftMass_pos (h:NormalCoeffs a μ) {d:ℝ} (hd:0<d):0<driftMass μ a d:=by
  let v:=fun j ω=>d-a j ω
  have G:Integrable (a 0) μ:=(h.gauss 0).memLp_two.integrable (by norm_num)
  have mv:μ[v 0]=d:=by dsimp [v];rw [integral_sub (integrable_const _) G,integral_const,h.centered];simp
  exact positive_drift_prefix (a:=v) (h.indep.comp (fun _ x=>d-x) (fun _=>measurable_const.sub measurable_id))
    (fun i=>(h.ident i).comp (measurable_const.sub measurable_id)) (fun i=>measurable_const.sub (h.meas i))
    ((integrable_const _).sub G) (mv.symm ▸ hd)
theorem chart_arg_mem {t:ℝ} (ht:0≤t):arg t∈Icc (0:ℝ) 1:=by
  refine ⟨?_,(le_abs_self _).trans (abs_arg t).le⟩
  rw [arg,tanh_eq];exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by positivity)
theorem favorable_chart_marginals (h:NormalCoeffs a μ) (d T:ℝ) (n:ℕ):
    driftMass μ a d≤barrierMass μ a (n+1) d (innerSet T 1) ∧
    driftMass μ a d≤barrierMass μ a (n+1) d (outerSet T 1):=by
  have Q (u:ℕ→ℝ) (G:u∈favorable d) {x:ℝ} (hx:x∈Icc (0:ℝ) 1):
      0<(kac (n+1) (fun i=>d-u i)).eval x:=
    positive_unit_of_prefix n _ (fun j _=>G j) x hx.1 hx.2
  constructor
  · refine measureReal_mono ?_ (measure_ne_top μ _)
    rintro ω hw x ⟨t,htt,rfl⟩
    change (kac (n+1) (fun i=>a i ω)).eval (1*arg t)≤_
    rw [one_mul]
    have eq:=Q (fun i=>a i ω) hw (chart_arg_mem htt.1)
    rw [drift_eval] at eq;exact (sub_pos.mp eq).le
  · have R:μ.real ((fun ω i=>a (revIndex n i) ω)⁻¹' favorable d)=driftMass μ a d:=
      congrArg ENNReal.toReal ((iid_reindexed_law h.indep h.ident h.meas (revIndex_injective n)).measure_mem_eq (favorable_meas d))
    rw [←R];refine measureReal_mono ?_ (measure_ne_top μ _)
    rintro ω hw x ⟨t,htt,hz,rfl⟩
    rw [one_mul] at hz ⊢
    let u:=fun i=>d-a i ω
    have H:=Q (fun i=>a (revIndex n i) ω) hw (chart_arg_mem htt.1)
    change 0<(kac (n+1) (fun i=>u (revIndex n i))).eval (arg t) at H
    rw [rev_eval_eq] at H
    have G:=reverse_eval n u (inv_ne_zero hz);rw [inv_inv] at G
    have K:0<(kac (n+1) u).eval (arg t)⁻¹:=by
      rw [←G];exact mul_pos H (pow_pos (inv_pos.mpr (lt_of_le_of_ne (chart_arg_mem htt.1).1 hz.symm)) n)
    change (kac (n+1) (fun i=>a i ω)).eval (arg t)⁻¹≤_
    change 0<(kac (n+1) (fun i=>d-a i ω)).eval (arg t)⁻¹ at K
    rw [drift_eval] at K;exact (sub_pos.mp K).le
#print axioms driftMass_pos
#print axioms favorable_chart_marginals
end KiwiLean.R033
