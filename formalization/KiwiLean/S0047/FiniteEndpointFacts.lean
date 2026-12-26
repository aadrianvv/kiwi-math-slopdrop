import KiwiLean.S0047.FiniteEndpointChildren

/-! A small local table of already certified evaluations can be
used at any point in an endpoint calculation. -/
namespace KiwiLean.S0047

abbrev EndpointFacts := List ((List ℕ × List ℕ) × ℤ)

def reuseEndpoint (T : EndpointFacts) (v c : List ℕ) : ℤ :=
  (T.lookup (v,c)).getD (directEndpoint v c)

theorem reuse_endpoint_eq (T : EndpointFacts)
    (known : ∀ t ∈ T, directEndpoint t.1.1 t.1.2 = t.2) : reuseEndpoint T = directEndpoint := by
  funext v c
  unfold reuseEndpoint
  induction T with
  | nil => simp
  | cons t T ih =>
    obtain ⟨⟨u,b⟩,x⟩ := t
    by_cases h : (v,c) = (u,b)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simpa using (known ((v,c),x) List.mem_cons_self).symm
    have E : (((u,b),x)::T).lookup (v,c) = T.lookup (v,c) := by
      simp only [List.lookup,beq_eq_false_iff_ne.mpr h]
    rw [E]
    exact ih (fun t ht => known t (List.mem_cons_of_mem _ ht))

#print axioms reuse_endpoint_eq
end KiwiLean.S0047
