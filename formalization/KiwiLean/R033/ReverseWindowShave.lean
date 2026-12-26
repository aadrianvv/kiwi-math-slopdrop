import KiwiLean.R033.ReverseWindowLaw
import KiwiLean.R033.ReverseConditional

/-! A uniform tightening estimate for a descending chain, permitting
an arbitrary cut through the last dyadic block. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal MeasureTheory Topology

theorem reverseWindow_shave (F : FBM.{0} (1/2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {l s : ℝ} {K : ℕ},
      l ≤ reverseClock s 1 → reverseClock s K ≤ l →
      ∀ f : ℝ → ℝ, Continuous f → (∀ t ∈ Icc l s, 0 ≤ f t) →
      ∀ c δ : ℝ, δ ∈ Icc (0:ℝ) 1 →
      (1-B*δ)*(reverseWindowMeasure F K).real (reverseWindowEvent F l s K f) ≤
        (reverseWindowMeasure F K).real (reverseWindowEvent F l s K (radialShave c (1/4) δ f)) := by
  obtain ⟨B,bp,price⟩ := finite_window_radial_shave (by norm_num : (0:ℝ)<1/4)
  refine ⟨B,bp,?_⟩
  intro l s K wide cover f cf fp c δ d
  obtain ⟨Q,T,p,read⟩ := reverseWindow_law F wide cover
  have band (t : ℝ) (ht : t ∈ Icc l s) := And.intro (exp_le_exp.mpr ht.1) (exp_le_exp.mpr ht.2)
  have ne := nonempty_Icc.mpr (reverseWindow_lt wide).le
  have eq (g : ℝ → ℝ) (cg : Continuous g) :
      (reverseWindowMeasure F K).real (reverseWindowEvent F l s K g) =
        Q.μ.real (below Q.X (Icc l s) g) := by
    have e : reverseWindowEvent F l s K g = T ⁻¹' below Q.X (Icc l s) g := by
      ext w
      simp only [reverseWindowEvent,historyTest,mem_preimage,mem_ofPred_eq,below,read]
    rw [e,below,measureReal_def,p.measure_preimage (light_window_below_meas Q _ ne cg).nullMeasurableSet]
    rfl
  rw [eq f cf,eq _ (radialShave_cont _ _ _ cf)]
  apply le_trans _ (price (exp_pos _) (reverseWindow_band wide) Q _ ne band f cf fp c δ d)
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  exact le_trans (le_of_eq (by ring : 1-B*δ = -B*δ+1)) (add_one_le_exp _)

#print axioms reverseWindow_shave
end KiwiLean.R033
