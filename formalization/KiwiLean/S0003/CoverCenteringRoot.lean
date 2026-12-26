import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Existence and uniqueness of the large root of the cover-time centering equation. -/
namespace KiwiLean.S0003
open Filter Topology Set
noncomputable section

def centerEquation (d x : ℝ) : ℝ := x - d * Real.log x

theorem centerEquation_strictMono (d : ℝ) (hd : 0 < d) :
    StrictMonoOn (centerEquation d) (Ici d) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici d)
  · intro x hx
    have hn : x ≠ 0 := (hd.trans_le hx).ne'
    exact (continuousAt_id.sub ((Real.continuousAt_log hn).const_mul d)).continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : d < x := hx
    have hp : 0 < x := hd.trans hx'
    have hder : HasDerivAt (fun y : ℝ => y - d * Real.log y) (1 - d * x⁻¹) x :=
      (hasDerivAt_id x).sub ((Real.hasDerivAt_log hp.ne').const_mul d)
    change 0 < deriv (fun y : ℝ => y - d * Real.log y) x
    rw [hder.deriv]
    rw [← div_eq_mul_inv]
    exact sub_pos.mpr ((div_lt_iff₀ hp).mpr (by simpa using hx'))

theorem centerEquation_unbounded (d : ℝ) (hd : 0 < d) :
    Tendsto (centerEquation d) atTop atTop := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have ht : ∀ᶠ x in atTop, Real.log x / x < 1 / (2*d) :=
    hlog.eventually (gt_mem_nhds (by positivity))
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [ht, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2*K)] with x hx hp hk
  have h1 := (div_lt_iff₀ hp).mp hx
  have h2 := (lt_div_iff₀ (by positivity : 0 < 2*d)).mp (show Real.log x < x/(2*d) by
    simpa [div_eq_mul_inv, mul_comm] using h1)
  dsimp [centerEquation]
  linarith

theorem centerEquation_unique_large (d t : ℝ) (hd : 0 < d)
    (ht : centerEquation d d < t) :
    ∃! x : ℝ, d ≤ x ∧ centerEquation d x = t := by
  have hev := (tendsto_atTop.1 (centerEquation_unbounded d hd)) t
  obtain ⟨B,hB,htB⟩ := (eventually_ge_atTop d).and hev |>.exists
  have hc : ContinuousOn (centerEquation d) (Icc d B) := by
    intro x hx
    have hn : x ≠ 0 := (hd.trans_le hx.1).ne'
    exact (continuousAt_id.sub ((Real.continuousAt_log hn).const_mul d)).continuousWithinAt
  obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc hB hc ⟨ht.le,htB⟩
  refine ⟨x,⟨hx.1,hxe⟩,?_⟩
  intro y hy
  exact (centerEquation_strictMono d hd).injOn hy.1 hx.1 (hy.2.trans hxe.symm)

#print axioms centerEquation_strictMono
#print axioms centerEquation_unique_large
end
end KiwiLean.S0003
