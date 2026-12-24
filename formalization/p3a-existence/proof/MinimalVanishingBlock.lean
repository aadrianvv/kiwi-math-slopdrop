import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem exists_minimal_vanishing_block {ι K : Type*} [AddCommGroup K]
    (S : Finset ι) (hS : S.Nonempty) (a : ι → K) (ha : ∀ i ∈ S, a i ≠ 0)
    (hz : ∑ i ∈ S, a i = 0) :
    ∃ T ⊆ S, 2 ≤ T.card ∧ (∑ i ∈ T, a i) = 0 ∧
      ∀ V ⊂ T, V.Nonempty → (∑ i ∈ V, a i) ≠ 0 := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases h : ∃ V ⊂ S, V.Nonempty ∧ (∑ i ∈ V, a i) = 0
    · obtain ⟨V,hV,hne,h0⟩ := h
      obtain ⟨T,hT,hcard,hzT,hmin⟩ :=
        ih V hV hne (fun i hi => ha i (hV.subset hi)) h0
      exact ⟨T,hT.trans hV.subset,hcard,hzT,hmin⟩
    · refine ⟨S,subset_rfl,?_,hz,fun V hV hv h0 => h ⟨V,hV,hv,h0⟩⟩
      by_contra ht
      have hcard := Finset.card_pos.mpr hS
      have hs : S.card = 1 := by omega
      obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
      exact ha i (Finset.mem_singleton_self _) (by simpa using hz)

#print axioms exists_minimal_vanishing_block
end KiwiLean.P3a
