import CoverExcessLeastResidues
import KiwiLean.P3aConstantFactors

namespace KiwiLean.P3a
open Finset
open scoped BigOperators Classical

private theorem sum_cover_modEq {ι : Type*} (S : Finset ι) {d : ℕ} (a b : ι → ℕ)
    (h : ∀ i∈S, a i ≡ b i [MOD d]) : (∑ i∈S,a i) ≡ (∑ i∈S,b i) [MOD d] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The finite minimum-over-residues calculation for repeated base-prime
slots, with threshold function extracted by the exact cover test. -/
theorem coverFoldSumset_iff_finite_residues {B : Finset ℕ} (hz : 0 ∈ B) {k : ℕ}
    (hk : k ∈ B) (hk0 : k ≠ 0) {E a v : ℕ} (hE : IsCoverExcess B E) (ha : 0 < a) :
    let L (r : Fin B.card) := leastCoverResidue B E r.val
      (coverResidueCandidates_nonempty hz hE r.isLt)
    FoldSumset (IsCoverExcess B) a v ↔
      ∃ r : Fin a → Fin B.card,
        (∑ i, L (r i)) ≤ v ∧ (∑ i, L (r i)) % B.card = v % B.card := by
  dsimp only
  let L (r : Fin B.card) := leastCoverResidue B E r.val
    (coverResidueCandidates_nonempty hz hE r.isLt)
  change FoldSumset (IsCoverExcess B) a v ↔ ∃ r : Fin a → Fin B.card,
    (∑ i, L (r i)) ≤ v ∧ (∑ i, L (r i)) % B.card = v % B.card
  have hL (r : Fin B.card) : IsCoverExcess B (L r) ∧ (L r) % B.card = r.val := by
    have H := Finset.min'_mem (coverResidueCandidates B E r.val)
      (coverResidueCandidates_nonempty hz hE r.isLt)
    obtain ⟨_,hr,hk⟩ := Finset.mem_filter.mp H
    exact ⟨(coverCostTest_iff _ _).mp hk,hr⟩
  constructor
  · rintro ⟨g,hg,hv⟩
    have hd : 0 < B.card := Finset.Nonempty.card_pos ⟨0,hz⟩
    let r (i : Fin a) : Fin B.card := ⟨g i % B.card,Nat.mod_lt _ hd⟩
    refine ⟨r,?_,?_⟩
    · rw [←hv]
      apply Finset.sum_le_sum
      intro i _
      exact (coverExcess_iff_leastResidue hz hk hk0 _ (g i) rfl).mp (hg i)
    · rw [←hv]
      exact sum_cover_modEq Finset.univ _ _ fun i _ => (hL (r i)).2
  · rintro ⟨r,hr,hmod⟩
    let s := ∑ i, L (r i)
    have hmod' : s ≡ v [MOD B.card] := hmod
    obtain ⟨m,hm⟩ := (Nat.modEq_iff_dvd' hr).mp hmod'
    have hvm : v = s+B.card*m := by omega
    let i0 : Fin a := ⟨0,ha⟩
    refine ⟨fun i => L (r i) + if i=i0 then B.card*m else 0,?_,?_⟩
    · intro i
      by_cases he : i=i0
      · simpa only [ite_eq_left he] using isCoverExcess_add_multiple B hz hk hk0 (hL (r i)).1 m
      · simpa only [ite_eq_right he,add_zero] using (hL (r i)).1
    · rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)]
      exact hvm.symm

#print axioms coverFoldSumset_iff_finite_residues
end KiwiLean.P3a
