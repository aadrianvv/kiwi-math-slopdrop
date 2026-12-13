import KiwiLean.P4b.FBMQuarterLaw
import KiwiLean.P4b.QuarterContacts

/-! Continuum tests are closed on compact paths. In particular no
uncountable intersection of arbitrary measurable sets is required. -/
namespace KiwiLean.P4b.FBM
open MeasureTheory ProbabilityTheory Set Real Quarter
open scoped unitInterval
noncomputable section

def areaTest (T : ℝ) (A : (ℝ → ℝ) → Prop) : Set C(I, ℝ) :=
  {g | A (fun t ↦ areaCLM T t g)}

structure FiniteTest (T : ℝ) (A : (ℝ → ℝ) → Prop) : Prop where
  closed : IsClosed (areaTest T A)
  window : ∀ u v : ℝ → ℝ, (∀ t ∈ Icc 0 T, u t = v t) → (A u ↔ A v)

variable {T : ℝ} {A : (ℝ → ℝ) → Prop}

lemma FiniteTest.event {Ω : Type*} (h : FiniteTest T A)
    (X : Ω → C(I, ℝ)) (Y : Ω → ℝ → ℝ)
    (he : ∀ t, 0 ≤ t → t ≤ T → ∀ ω, areaCLM T t (X ω) = Y ω t) :
    X ⁻¹' areaTest T A = {ω | A (Y ω)} := by
  ext ω
  exact h.window _ (Y ω) fun t ht ↦ he t ht.1 ht.2 ω

lemma interval_test {u : ℝ} (hu : 0 ≤ u) (f : ℝ → ℝ) :
    FiniteTest T (fun g ↦ ∀ t ∈ Icc u T, g t ≤ f t) := by
  constructor
  · simp only [areaTest,ofPred_forall]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
      isClosed_le (areaCLM T t).continuous continuous_const
  intro v w h
  exact forall_congr' fun t ↦ forall_congr' fun ht ↦ by
    rw [h t ⟨hu.trans ht.1,ht.2⟩]

lemma integer_test (N : ℕ) : FiniteTest (2*N) (integerTest N) := by
  constructor
  · simp only [areaTest,integerTest,ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le (areaCLM _ j).continuous continuous_const
  intro v w h
  exact forall_congr' fun j ↦ forall_congr' fun _ ↦ forall_congr' fun hj ↦ by
    rw [h j ⟨Nat.cast_nonneg _,by exact_mod_cast hj⟩]

#print axioms interval_test
#print axioms integer_test
end
end KiwiLean.P4b.FBM
