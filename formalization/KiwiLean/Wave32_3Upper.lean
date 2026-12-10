module

public import KiwiLean.Wave32_3Glue
public import KiwiLean.Wave32_3Extend

public section
namespace KiwiLean.Wave32_3

/-- The Drera–Spiga upper bound for triples, including all residues and 6 ≤ n < 13. -/
theorem johnson_triples_upper (n : ℕ) (hn : 6 ≤ n) :
    ∃ L : Finset (Finset (Fin n)), TripleFamily L ∧ Resolves L ∧
      L.card ≤ 8*(n/13)+2*(n%13) := by
  by_cases hq : n/13 = 0
  · obtain ⟨L,ht,hc,hr⟩ := block6
    have H := extend_many (by decide : 6 ≤ 6) ht hr (n-6)
    have e : 6 + (n-6) = n := by omega
    let P (k : ℕ) := ∃ M : Finset (Finset (Fin k)), TripleFamily M ∧ Resolves M ∧
      M.card ≤ L.card + 2*(n-6)
    obtain ⟨M,htM,hrM,hcM⟩ := (congrArg P e).mp H
    exact ⟨M,htM,hrM,by omega⟩
  · obtain ⟨L,ht,hc,hr⟩ := resolving_multiples (n/13) (by omega)
    have hbase : 6 ≤ 13*(n/13) := by omega
    have H := extend_many hbase ht hr (n%13)
    have e := Nat.div_add_mod n 13
    let P (k : ℕ) := ∃ M : Finset (Finset (Fin k)), TripleFamily M ∧ Resolves M ∧
      M.card ≤ L.card + 2*(n%13)
    obtain ⟨M,htM,hrM,hcM⟩ := (congrArg P e).mp H
    exact ⟨M,htM,hrM,by omega⟩

#print axioms johnson_triples_upper
end KiwiLean.Wave32_3
