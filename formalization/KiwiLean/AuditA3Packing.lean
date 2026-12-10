module

public import KiwiLean.AuditA3MassLaws
public import KiwiLean.AuditA3Split
import Mathlib.Algebra.BigOperators.Fin

/-! Choosing a maximizing split polynomial for each positive degree in a residue-class split. -/

@[expose] public section
namespace KiwiLean.AuditA3

open Finset

private theorem pack_maximizers {p : ℕ} (hp : p.Prime) (t : ℕ) (parts : List ℕ)
    (bins : ℕ) (hlen : parts.length ≤ bins) (hpos : ∀ a ∈ parts, 0 < a) :
    ∃ L : Fin bins → List ℤ, (∑ i, (L i).length) = parts.sum ∧
      (∑ i, if (L i).length = 0 then (0 : ℚ)
        else (rootCount p (t - (L i).length) (splitPolynomial (L i)) : ℚ) /
          (p : ℚ)^(t - (L i).length)) = splitScore (mass p) t parts := by
  induction parts generalizing bins with
  | nil =>
    exact ⟨fun _ => [], by simp, by simp [splitScore]⟩
  | cons a parts ih =>
    cases bins with
    | zero => simp at hlen
    | succ bins =>
      have htail : parts.length ≤ bins := by simpa using hlen
      have ha : 0 < a := hpos a (List.mem_cons_self ..)
      obtain ⟨L₀, hL₀, hmax⟩ := maxRoots_attained_split hp a (t - a)
      obtain ⟨L, hsum, hscore⟩ := ih bins htail
        (fun i hi => hpos i (List.mem_cons_of_mem _ hi))
      refine ⟨Fin.cons L₀ L, ?_, ?_⟩
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hL₀, hsum, List.sum_cons]
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hL₀, ha.ne', ite_false, hmax, hscore,
          splitScore, List.map_cons, List.sum_cons, mass]

/-- Assign every positive part to a separate residue slot, realizing its maximal contribution. -/
theorem exists_packed_maximizers {p d : ℕ} (hp : p.Prime) (n : ℕ) {parts : List ℕ}
    (hs : Split p d parts) :
    ∃ L : Fin p → List ℤ, (∑ i, (L i).length) = d ∧
      (∑ i, if (L i).length = 0 then (0 : ℚ)
        else (rootCount p (n + 1 - (L i).length) (splitPolynomial (L i)) : ℚ) /
          (p : ℚ)^(n + 1 - (L i).length)) = splitScore (mass p) (n + 1) parts := by
  obtain ⟨L, hsum, hscore⟩ := pack_maximizers hp (n + 1) parts p hs.1 hs.2.1
  exact ⟨L, hsum.trans hs.2.2, hscore⟩

#print axioms exists_packed_maximizers

end KiwiLean.AuditA3
