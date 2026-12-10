module
public import KiwiLean.Wave50_8Comparison
public import KiwiLean.Wave50_8ExactReindex

/-! Elizalde–Troyka Conjecture 5.1 for all nontrivial descent sets. -/
public section
namespace KiwiLean.Wave50_8
open Filter Wave50_8DivisorLimit

theorem uniform_cycle_fraction :
    UniformCycleFraction := by
  apply uniformCycleFraction_of_sqrt_comparison Wave50_8ExactReindex.signedDivisorIdentity (C := 2)
  apply Filter.Eventually.of_forall
  intro n I hI d hd
  obtain ⟨hdn,_,hd₂⟩ := mem_nonidentityDivisors_iff.mp hd
  have hn : n / d * d = n := Nat.div_mul_cancel hdn
  simpa only [hn] using sampled_descent_comparison (m := n/d) hd₂ (I := I) (by simpa only [hn] using hI)

#print axioms uniform_cycle_fraction
end KiwiLean.Wave50_8
