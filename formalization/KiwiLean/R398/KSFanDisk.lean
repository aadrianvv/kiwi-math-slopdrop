import KiwiLean.R398.KSFanCycle
import KiwiLean.R398.KSChartTrace

/-!
# Transporting nonzero initial velocities through the actual chart

Factor out the displacement before applying the conformal map.
The divided difference is continuous on the whole closed domain,
nonzero away from the base by injectivity, and nonzero at the base
by the conformal inverse identity.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Fan

open Set Metric Real Cardy Boundary
open scoped Topology
noncomputable section
open KiwiLean.R404.Triangular Filter

variable {V : Set Site} {z : ℂ} {a : ℝ} {q p : ℝ → ℂ} (D : Pointed V)

theorem relative_slope (hz : z ∈ tileRegion V) :
    DifferentiableAt ℂ D.relative z ∧ deriv D.relative z ≠ 0 := by
  have int : tileRegion V ∈ 𝓝 z := isOpen_interior.mem_nhds hz
  have back := D.back.1.differentiableAt int
  have forth := D.regular.1.differentiableAt (isOpen_ball.mem_nhds (D.onto hz))
  have eq : D.map ∘ D.project =ᶠ[𝓝 z] id := by
    filter_upwards [int] with w hw
    exact D.right (subset_closure hw)
  have val := eq.deriv_eq
  rw [(forth.hasDerivAt.comp z back.hasDerivAt).deriv,deriv_id] at val
  have d := back.hasDerivAt.const_mul D.d⁻¹
  refine ⟨d.differentiableAt,?_⟩
  have ds : deriv D.relative z = D.d⁻¹ * deriv D.project z := d.deriv
  rw [ds]
  exact mul_ne_zero (inv_ne_zero D.nz) (by intro h;rw [h,mul_zero] at val;exact zero_ne_one val)

theorem divided_ne (hz : z ∈ tileRegion V) {w : ℂ} (hw : w ∈ closure (tileRegion V)) :
    dslope D.relative z w ≠ 0 := by
  rcases eq_or_ne w z with rfl|off
  · rw [dslope_same];exact (relative_slope D hz).2
  rw [dslope_of_ne _ off,slope_def_field]
  exact div_ne_zero (sub_ne_zero.mpr (fun e => off (D.relative_inj hw (subset_closure hz) e)))
    (sub_ne_zero.mpr off)

def velocity (z : ℂ) (q : ℝ → ℂ) (t : ℝ) :=
  q t * dslope D.relative z (curve z q t)

theorem velocity_eval (z : ℂ) (q : ℝ → ℂ) (t : ℝ) :
    curve (D.relative z) (velocity D z q) t = D.relative (curve z q t) := by
  have e := sub_smul_dslope D.relative z (curve z q t)
  rw [smul_eq_mul,show curve z q t - z = ↑t*q t by unfold curve;ring] at e
  rw [curve,velocity,← mul_assoc,e,add_sub_cancel]

theorem velocity_start (z : ℂ) (q : ℝ → ℂ) :
    velocity D z q 0 = q 0 * deriv D.relative z := by
  rw [velocity,show curve z q 0 = z by simp [curve],dslope_same]

theorem velocity_leg (hz : z ∈ tileRegion V) (hc : ContinuousOn q seg)
    (nz : ∀ t ∈ seg, q t ≠ 0) (inside : ∀ t ∈ seg, curve z q t ∈ closure (tileRegion V))
    (endpt : curve z q 1 = D.edge a) :
    Leg (D.relative z) a (velocity D z q) := by
  have ci : ContinuousOn (curve z q) seg :=
    continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul hc)
  have cg : ContinuousOn (dslope D.relative z) (closure (tileRegion V)) :=
    (continuousOn_dslope (mem_of_superset (isOpen_interior.mem_nhds hz) subset_closure)).mpr
      ⟨D.relative_cont,(relative_slope D hz).1⟩
  refine ⟨hc.mul (cg.comp ci (fun _ ht => inside _ ht)),
    fun t ht => mul_ne_zero (nz t ht) (divided_ne D hz (inside t ht)),?_,?_⟩
  · intro t ht
    rw [velocity_eval,D.relative_size,← dist_zero_right,← mem_closedBall]
    exact D.toDiskMap.project_closure (inside t ht)
  rw [velocity_eval,endpt,D.relative_edge]

theorem velocity_apart (hq : ∀ t ∈ seg, curve z q t ∈ closure (tileRegion V))
    (hp : ∀ t ∈ seg, curve z p t ∈ closure (tileRegion V)) (off : Apart z q p) :
    Apart (D.relative z) (velocity D z q) (velocity D z p) := by
  intro r hr t ht pos eq
  rw [velocity_eval,velocity_eval] at eq
  exact off _ hr _ ht pos (D.relative_inj (hq _ hr) (hp _ ht) eq)

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Fan
