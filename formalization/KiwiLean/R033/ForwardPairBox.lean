import KiwiLean.R033.ForwardContinuumBox
import KiwiLean.R033.PhysicalCutPosterior

/-! Independent signs give one common measurable box in the product. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss

theorem forward_pair_box (F : FBM.{0} (1/2)) {J D : ℝ} (jp : 0 ≤ J) (dp : 0 ≤ D) :
    ∃ r : ℝ, 0 < r ∧ ∀ {a b : ℝ}, 0 < a → 2*a ≤ b →
      ∀ (Q : PathLaw (windowKernel a b)), ∃ p : ℝ, 0 < p ∧
      ∀ (f : ℝ → ℝ), Continuous f → (∀ t, 0 ≤ f t) →
      ∃ E W : Set (Q.Ω × Q.Ω), MeasurableSet E ∧ MeasurableSet W ∧
        p ≤ (Q.μ.prod Q.μ).real W ∧ r * (Q.μ.prod Q.μ).real W ≤ (Q.μ.prod Q.μ).real E ∧
        ∀ y : Bool → ℝ → ℝ, (∀ sg, goodSuffix (log a) (log b) J D (1/2) f (y sg)) →
          E ⊆ {w | ∀ sg t, log a ≤ t → Q.X t (cutSign sg w) + y sg t ≤ f t} ∧
          {w | ∀ sg, ∀ t ∈ Icc (log a) (log b), Q.X t (cutSign sg w) + y sg t ≤ f t} ⊆ W := by
  obtain ⟨r,rp,pack⟩ := forward_continuum_box F jp dp
  refine ⟨r*r,mul_pos rp rp,?_⟩
  intro a b ap wide Q
  have ab : a < b := by linarith only [ap,wide]
  let S := Icc (log a) (log b)
  let A := below Q.X S (fun _ => 0)
  have p : 0 < Q.μ.real A := physical_window_mass_pos ap ab Q S
    (fun t h => ⟨(log_le_iff_le_exp ap).mp h.1,(le_log_iff_exp_le (ap.trans ab)).mp h.2⟩)
    _ (fun t _ => le_rfl)
  refine ⟨_,mul_pos p p,?_⟩
  intro f cf fp
  obtain ⟨E,W,me,mw,wp,price,base,fit⟩ := pack ap wide Q f cf fp
  refine ⟨E ×ˢ E,W ×ˢ W,me.prod me,mw.prod mw,?_,?_,?_⟩
  · have le := measureReal_mono (show A ⊆ W from base) (measure_ne_top Q.μ _)
    simp only [Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
    exact mul_self_le_mul_self p.le le
  · simp only [Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
    rw [mul_mul_mul_comm]
    exact mul_self_le_mul_self (mul_nonneg rp.le wp.le) price
  intro y good
  constructor
  · intro w hw sg
    apply (fit (y sg) (good sg)).1
    cases sg
    · exact hw.1
    exact hw.2
  intro w hw
  exact ⟨(fit _ (good false)).2 (hw false),(fit _ (good true)).2 (hw true)⟩

#print axioms forward_pair_box
end KiwiLean.R033
