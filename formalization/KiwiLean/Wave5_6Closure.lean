import KiwiLean.Wave5_6FullFamily

namespace KiwiLean.Wave5_6.FullFamily

open KiwiLean.Wave5_6
open KiwiLean.Wave5_6.General
open KiwiLean.Wave5_6.Criterion
open Filter Topology
open scoped ENNReal

theorem wave5_6_ranked_closure :
    (∃ σ : Perm 6, (∀ i, (σ i).val+1 = pattern i.val) ∧
      (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).radius ≤ 8 ∧
      ∀ f : ℂ → ℂ, f =ᶠ[nhds 0]
        (fun z => ((complexSeries (avoidanceEGF (σ:=σ))).sum z)⁻¹) →
        ¬ Differentiable ℂ f) ∧
    (∀ m : ℕ, 6 ≤ m → Even m → HasCounterexample m) ∧
    (∀ m : ℕ, 2 ≤ m → (∀ s, m ≠ 1+2^s ∧ m ≠ 1+3*2^s) →
      HasCounterexample m) := by
  exact ⟨six_letter_family_example, every_even_length_not_entire, sparse_exceptions_only⟩

#print axioms six_letter_family_example
#print axioms every_even_length_not_entire
#print axioms sparse_exceptions_only
#print axioms wave5_6_ranked_closure

end KiwiLean.Wave5_6.FullFamily
