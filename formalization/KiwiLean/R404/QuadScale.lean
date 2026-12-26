import KiwiLean.R404.QuadSchwarz

/-! Compare two normalized disk coordinates by shrinking
each physical domain into the other. The estimate uses the product
of the two scale factors, so the conformal radii cancel. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

variable {V W : Set Site} {p q : ℝ} (D : DiskMap V) (E : DiskMap W)

def Fits (V W : Set Site) (p : ℝ) :=
  MapsTo (fun z => (p:ℂ)*z) (tileRegion V) (tileRegion W)

def changeScale (D : DiskMap V) (E : DiskMap W) (p : ℝ) :=
  fun z => E.project ((p:ℂ)*D.map z)

theorem scale_data (sub : Fits V W p) :
    DifferentiableOn ℂ (changeScale D E p) (ball 0 1) ∧
    MapsTo (changeScale D E p) (ball 0 1) (ball 0 1) ∧
    changeScale D E p 0 = 0 ∧ deriv (changeScale D E p) 0 = ((p*radius V / radius W : ℝ) : ℂ) := by
  refine ⟨E.back.1.comp (D.regular.1.const_mul _) (sub.comp D.into),
    fun _ h => E.onto (sub (D.into h)),by simp [changeScale,D.zero,E.back_zero],?_⟩
  have hd : HasDerivAt E.project (radius W : ℂ)⁻¹ ((p:ℂ)*D.map 0) := by
    rw [D.zero,mul_zero,← E.deriv_project]
    exact E.back_differentiable.hasDerivAt
  refine (hd.comp 0 (D.differentiable.hasDerivAt.const_mul (p:ℂ))).deriv.trans ?_
  rw [Complex.ofReal_div,Complex.ofReal_mul,D.deriv_map,div_eq_mul_inv,mul_comm]

include D E in
theorem scale_bound (sub : Fits V W p) (pp : 0 < p) :
    p*radius V ≤ radius W := by
  obtain ⟨df,into,base,der⟩ := scale_data D E sub
  have sm : MapsTo (changeScale D E p) (ball 0 1) (closedBall (changeScale D E p 0) 1) := by
    rw [base]
    exact fun _ h => ball_subset_closedBall (into h)
  have le := Complex.norm_deriv_le_div_of_mapsTo_ball df sm zero_lt_one
  have ap := D.pos
  have bp := E.pos
  rwa [der,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),div_one,
    div_le_one bp] at le

theorem scale_dist (sub : Fits V W p) (rev : Fits W V q)
    (pp : 0 < p) (qp : 0 < q) {x : ℂ} (hx : x ∈ tileRegion V) :
    dist (E.project ((p:ℂ)*x)) (D.project x) * D.depth x ≤ 2*(1-p*q) := by
  obtain ⟨df,into,base,der⟩ := scale_data D E sub
  have pos := D.pos
  have big := E.pos
  have le := (div_le_one big).mpr (scale_bound D E sub pp)
  have est := self_estimate df into base der (by positivity) le (D.onto hx)
  rw [changeScale,D.right (subset_closure hx)] at est
  refine est.trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ?_) (by norm_num))
  rw [le_div_iff₀ big,mul_assoc]
  exact mul_le_mul_of_nonneg_left (scale_bound E D rev qp) pp.le

#print axioms scale_dist

end
end KiwiLean.R404.Triangular.QuadLimit
