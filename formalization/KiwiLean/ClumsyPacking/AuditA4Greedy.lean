import Mathlib.Tactic
import Mathlib.Data.Fin.Tuple.Basic

namespace KiwiLean.AuditA4

/-- Descending shifts give lists of lengths at least 1,2,...; choose
one fresh token at each index, without any compactness or Hall premise. -/
theorem greedy_distinct_representatives {α : Type*} [DecidableEq α] (n : ℕ)
    (L : Fin n → Finset α) (hL : ∀ i, i.val+1≤(L i).card) :
    ∃ f : Fin n → α, Function.Injective f ∧ ∀ i, f i∈L i := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0,fun x => Fin.elim0 x,fun x => Fin.elim0 x⟩
  | succ n ih =>
    obtain ⟨g,hg,hL'⟩ := ih (fun i => L i.castSucc) (fun i => hL i.castSucc)
    let used := (Finset.univ : Finset (Fin n)).image g
    have hu : used.card=n := by simp [used,Finset.card_image_of_injective _ hg]
    have hn : ¬ L (Fin.last n) ⊆ used := by
      intro H
      have HC := Finset.card_le_card H
      have HL := hL (Fin.last n)
      simp only [Fin.val_last] at HL
      omega
    obtain ⟨a,ha,hnot⟩ := Finset.not_subset.mp hn
    let f : Fin (n+1) → α := Fin.lastCases a g
    refine ⟨f,?_,?_⟩
    · intro i j h
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j =>
          have HE : a=g j := by simpa [f] using h
          exact (hnot (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,HE.symm⟩)).elim
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          have HE : g i=a := by simpa [f] using h
          exact (hnot (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,HE⟩)).elim
        | cast j =>
          have HE : g i=g j := by simpa [f] using h
          exact congrArg Fin.castSucc (hg HE)
    · intro i
      induction i using Fin.lastCases with
      | last => simpa [f] using ha
      | cast i => simpa [f] using hL' i

#print axioms greedy_distinct_representatives
end KiwiLean.AuditA4
