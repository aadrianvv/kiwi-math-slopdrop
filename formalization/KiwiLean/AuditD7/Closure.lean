import KiwiLean.AuditD7.RationalWitness

namespace KiwiLean.AuditD7

theorem audit_d7_ranked_closure :
    (∃ L : ℕ,
      (∀ n, Nat.card (Layer L n) < Nat.card {u : Pair L // Cross u}) ∧
      (∀ u v : Pair L, Cross u → Cross v → u.1 ⊆ v.1 → u.2 ⊆ v.2 → u = v) ∧
      (∀ u : Pair L, Cross u → IsMinor u.1 u.2)) ∧
    (∃ L : ℕ,
      (∀ n, Nat.card {u : Pair L // IsNonzeroMinor (rationalMat L) u.1 u.2 ∧ u.1.card = n} <
        Nat.card {u : Pair L // Cross u}) ∧
      (∀ u v : Pair L, Cross u → Cross v → u.1 ⊆ v.1 → u.2 ⊆ v.2 → u = v) ∧
      (∀ u : Pair L, Cross u → IsNonzeroMinor (rationalMat L) u.1 u.2)) := by
  refine ⟨⟨(2^23), determinant_minor_not_sperner (2^23) le_rfl⟩,
    ⟨(2^23), rational_determinant_minor_not_sperner (2^23) le_rfl⟩⟩

#print axioms audit_d7_ranked_closure

end KiwiLean.AuditD7
