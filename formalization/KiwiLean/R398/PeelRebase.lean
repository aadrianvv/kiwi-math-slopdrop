import KiwiLean.R398.PeelEngine

/-!
# Changing the angular lift after a single tile reveal

One positive measure on the replacement arc drives all six auxiliary
marks and the true other mark. For the latter the orientation is
reversed. Translation and reflection give the measure used in
the block's starting chart.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

structure Arc (u δ : ℝ) where
  measure : Measure ℝ
  finite : IsFiniteMeasure measure
  mass : measure.real univ = δ
  support : ∀ᵐ t ∂measure, |t| ≤ u
  clock : δ ≤ u^2
  tip : ℝ
  step : |tip| ≤ u

namespace Arc

variable {u δ : ℝ} (L : Arc u δ)

def carries (σ a b : ℝ) : Prop :=
  |b-a| ≤ u ∧ (∀ᵐ t ∂L.measure, a ≤ 1 → σ*t ≤ b) ∧
    b-a = ∫ t, kernel (b-σ*t) ∂L.measure

def reflects (a b : ℝ) : Prop :=
  L.carries (-1) a b ∨ (|b-a| ≤ u ∧ |a| ≤ u ∧ a ≤ b)

include L in
theorem elapsed : 0 ≤ δ := measureReal_nonneg.trans_eq L.mass

theorem rebase {σ a b w : ℝ} (orient : |σ| = 1) (carry : L.carries σ a b)
    (tiny : u ≤ 1/100) (tip : |w| ≤ u) : AngleStep u (a+w) (b+w) δ := by
  let f := fun t => σ*t+w
  have mf : Measurable f := by unfold f;fun_prop
  obtain ⟨step,side,eq⟩ := carry
  refine ⟨L.elapsed,by rwa [add_sub_add_right_eq_sub],Or.inl ?_⟩
  let _ : IsFiniteMeasure L.measure := L.finite
  refine ⟨L.measure.map f,inferInstance,?_,?_,?_⟩
  · rw [measureReal_def,Measure.map_apply mf MeasurableSet.univ,preimage_univ]
    exact L.mass
  · have meas : MeasurableSet {t : ℝ | |t| ≤ 4*u ∧ (a+w ≤ 1/2 → t ≤ b+w)} := by
      by_cases low : a+w ≤ 1/2
      · simp only [low,true_implies]
        exact (measurableSet_le (show Measurable (fun x : ℝ => |x|) from by fun_prop) measurable_const).inter
          (measurableSet_le measurable_id measurable_const)
      · simp only [low,false_implies,and_true]
        exact measurableSet_le (show Measurable (fun x : ℝ => |x|) from by fun_prop) measurable_const
    apply (ae_map_iff mf.aemeasurable meas).mpr
    filter_upwards [L.support,side] with t ht hs
    have le : |σ*t| ≤ u := by rwa [abs_mul,orient,one_mul]
    refine ⟨(abs_add_le _ _).trans (by linarith only [le,tip,abs_nonneg w]),?_⟩
    intro low
    exact add_le_add_left (hs (by linarith only [low,tiny,(abs_le.mp tip).1])) _
  · have mk : Measurable (fun t => kernel (b+w-t)) := by
      simp_rw [kernel,cot_eq_cos_div_sin]
      fun_prop
    rw [integral_map mf.aemeasurable mk.aestronglyMeasurable,add_sub_add_right_eq_sub]
    simpa only [f,add_sub_add_right_eq_sub] using eq

theorem rebase_other {a b w : ℝ} (carry : L.reflects a b)
    (tiny : u ≤ 1/100) (tip : |w| ≤ u) : AngleStep u (a+w) (b+w) δ := by
  rcases carry with surv|⟨step,near,le⟩
  · exact L.rebase (by norm_num : |(-1:ℝ)| = 1) surv tiny tip
  · refine ⟨L.elapsed,by rwa [add_sub_add_right_eq_sub],Or.inr ⟨?_,add_le_add_left le w⟩⟩
    exact (abs_add_le _ _).trans (by linarith only [near,tip,abs_nonneg w])

end Arc
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
