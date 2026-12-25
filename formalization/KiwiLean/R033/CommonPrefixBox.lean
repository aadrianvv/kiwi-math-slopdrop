import KiwiLean.R033.SuffixPriceUnique
import Mathlib.Probability.ConditionalProbability

/-! A common set of prefixes suffices for the uniform price in the
endpoint argument. Both prices can tend to zero with the cut. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory
open scoped ENNReal MeasureTheory
variable {X : Type} [MeasurableSpace X]

def CommonPrefixBox (P Q : Measure (ℕ → X))
    (γ : ∀ n : ℕ, Measure (Fin n → X))
    (A : ∀ n : ℕ, Set ((Fin n → X) × (ℕ → X))) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧
    ∃ G : Set (ℕ → X), MeasurableSet G ∧
    P.real (suffixAt m ⁻¹' Gᶜ) ≤ δ ∧ Q.real (suffixAt m ⁻¹' Gᶜ) ≤ δ ∧
    ∃ a : ℝ, 0 < a ∧ ∃ D : Set (Fin m → X), MeasurableSet D ∧
    c * a ≤ (γ m).real D ∧ D ×ˢ G ⊆ A m ∧
    ∀ y ∈ G, (γ m).real {u | (u,y) ∈ A m} ≤ a

theorem CommonPrefixBox.price {P Q : Measure (ℕ → X)}
    {γ : ∀ n : ℕ, Measure (Fin n → X)} [∀ n, IsProbabilityMeasure (γ n)]
    {A : ∀ n : ℕ, Set ((Fin n → X) × (ℕ → X))}
    (h : CommonPrefixBox P Q γ A) : UniformPrefixPrice P Q γ A := by
  intro δ dp
  obtain ⟨c,cp,good⟩ := h δ dp
  refine ⟨c,cp,fun n => ?_⟩
  obtain ⟨m,le,G,mg,pl,ql,a,ap,D,md,lo,sub,hi⟩ := good n
  have pos : γ m D ≠ 0 := by
    intro z
    rw [measureReal_def,z,ENNReal.toReal_zero] at lo
    exact (mul_pos cp ap).not_ge lo
  refine ⟨m,le,G,mg,pl,ql,a,ap,cond (γ m) D,cond_isProbabilityMeasure pos,?_,hi⟩
  intro B _ y hy
  calc c * a * (cond (γ m) D).real B
      ≤ (γ m).real D * (cond (γ m) D).real B := mul_le_mul_of_nonneg_right lo measureReal_nonneg
    _ = (γ m).real (D ∩ B) := by
      rw [mul_comm,measureReal_def,measureReal_def,measureReal_def,
        ← ENNReal.toReal_mul,cond_mul_eq_inter md B (γ m)]
    _ ≤ _ := by
      refine measureReal_mono ?_
      intro x hx
      exact ⟨@sub (x,y) ⟨hx.1,hy⟩,hx.2⟩

#print axioms CommonPrefixBox.price
end KiwiLean.R033
