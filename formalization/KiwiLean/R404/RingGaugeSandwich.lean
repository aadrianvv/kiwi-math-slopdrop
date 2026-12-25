import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Two-sided error on painted shapes from a one-sided chart estimate

For a fixed disk chart the almost-linear forward estimate gives only
an outer inclusion directly.  For the inner inclusion follow a radius
in the image back through the chart.  It cannot cross the boundary of
the source gauge ball as long as the boundary's image stays outside.
This asks for no derivative or distortion bound on the inverse.
-/

noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric

/-- Only boundary values of the forward map and continuity of the
inverse along one segment are needed for the inner inclusion.  The
source and target may use different gauges. -/
theorem inside_from_rim
    (f g : ℂ → ℂ) (A B : ℂ → ℝ) (ac : Continuous A) (a0 : A 0 = 0)
    (gz : g 0 = 0) (gc : ContinuousOn g (closedBall 0 1))
    (inverse : LeftInvOn f g (closedBall 0 1))
    (hom : ∀ t : ℝ, 0 ≤ t → ∀ w : ℂ, B (t • w) = t*B w)
    {r b : ℝ} (rp : 0 < r) (rim : ∀ z, A z = r → b ≤ B (f z))
    {w : ℂ} (wd : ‖w‖ ≤ 1) (wn : 0 ≤ B w) (bw : B w < b) :
    A (g w) < r := by
  let seg : ℝ → ℂ := fun t => t • w
  have within : MapsTo seg (Icc 0 1) (closedBall 0 1) := by
    intro t ht
    rw [mem_closedBall,dist_zero_right]
    change ‖t • w‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)).trans (by simpa using wd)
  have hc : ContinuousOn (fun t => A (g (seg t))) (Icc 0 1) :=
    ac.continuousOn.comp (gc.comp (show ContinuousOn seg (Icc 0 1) from
      (continuous_id.smul continuous_const).continuousOn) within) (mapsTo_univ _ _)
  by_contra! h
  have bounds : r ∈ Icc (A (g (seg 0))) (A (g (seg 1))) := by
    simpa [seg,gz,a0] using And.intro rp.le h
  obtain ⟨t,ht,atR⟩ := intermediate_value_Icc zero_le_one hc bounds
  have lb := rim (g (seg t)) atR
  rw [inverse (within ht)] at lb
  have eq : B (seg t) = t*B w := hom t ht.1 w
  rw [eq] at lb
  exact bw.not_ge (lb.trans ((mul_le_mul_of_nonneg_right ht.2 wn).trans_eq (one_mul _)))

/-- A two-sided inner and outer shape sandwich.  The outer estimate is
only required on the source gauge ball, so no regularity of its outer
domain, boundary or conformal chart is implicit. -/
theorem shape_sandwich
    (f g : ℂ → ℂ) (A B : ℂ → ℝ) (ac : Continuous A) (a0 : A 0 = 0)
    (gz : g 0 = 0) (gc : ContinuousOn g (closedBall 0 1))
    (inverse : LeftInvOn f g (closedBall 0 1))
    (hom : ∀ t : ℝ, 0 ≤ t → ∀ w : ℂ, B (t • w) = t*B w)
    (nn : ∀ w, 0 ≤ B w)
    {r c err : ℝ} (rp : 0 < r) (cp : 0 ≤ c)
    (error : ∀ z, A z ≤ r → |B (f z)-c*A z| ≤ err) :
    ({w : ℂ | ‖w‖ ≤ 1 ∧ B w < c*r-err} ⊆ f '' {z : ℂ | A z < r}) ∧
    (f '' {z : ℂ | A z ≤ r} ⊆ {w : ℂ | B w ≤ c*r+err}) := by
  constructor
  · intro w hw
    have d : w ∈ closedBall (0:ℂ) 1 := by rw [mem_closedBall,dist_zero_right];exact hw.1
    refine ⟨g w,inside_from_rim f g A B ac a0 gz gc inverse hom rp ?_ hw.1 (nn w) hw.2,
      inverse d⟩
    intro z eq
    have h := (abs_le.mp (error z eq.le)).1
    linarith only [h,congrArg (fun t => c*t) eq]
  · rintro w ⟨z,hz,rfl⟩
    change B (f z) ≤ c*r+err
    linarith only [(abs_le.mp (error z hz)).2,mul_le_mul_of_nonneg_left hz cp]

#print axioms inside_from_rim
#print axioms shape_sandwich
end KiwiLean.R404.RingTransfer
