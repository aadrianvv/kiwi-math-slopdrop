import KiwiLean.R209.TemplateTable
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Preorder.Finite

/-!
# R209: finite counting proof for the small-order family

Permuting the letters of a prescribed h-subset freely and fixing the
other letters factors all orders into h! relative orders on the subset.
A union bound on finite cardinalities then gives the exact factorial
criterion for growing a pairwise low-LCS family. No running time or
conditional-expectations implementation is asserted.
-/

namespace KiwiLean.R209

open Equiv

variable {A : Type*} [Fintype A] [LinearOrder A]

/-- The permutations whose induced order agrees with the reference on s. -/
noncomputable def agreeingPermutations (reference : Perm A) (s : Finset A) : Finset (Perm A) := by
  classical
  exact Finset.univ.filter fun candidate => OrderAgreement reference candidate s

theorem mem_agreeingPermutations {reference candidate : Perm A} {s : Finset A} :
    candidate ∈ agreeingPermutations reference s ↔ OrderAgreement reference candidate s := by
  classical
  simp [agreeingPermutations]

private noncomputable def restrictedRanks (s : Finset A) (key : Perm A) : s ≃ Fin s.card :=
  rankOfKey (fun a : s => key a) (key.injective.comp Subtype.val_injective) (Fintype.card_coe s)

omit [Fintype A] in
private theorem restrictedRanks_lt_iff (s : Finset A) (key : Perm A) (a b : s) :
    restrictedRanks s key a < restrictedRanks s key b ↔ key a < key b :=
  rankOfKey_lt_iff _ _ _ a b

omit [Fintype A] in
private theorem supported_permutation_rigid (s : Finset A) (reference : Perm A) (w : Perm s)
    (ordered : ∀ a b : s, reference a < reference b → reference (w a) < reference (w b))
    (a : s) : w a = a := by
  let ranks := restrictedRanks s reference
  let conjugate := (ranks.symm.trans w).trans ranks
  have mono : StrictMono conjugate := by
    intro i j ij
    change ranks (w (ranks.symm i)) < ranks (w (ranks.symm j))
    apply (restrictedRanks_lt_iff s reference _ _).2
    apply ordered
    apply (restrictedRanks_lt_iff s reference _ _).1
    simpa [ranks] using ij
  have fixes := congrFun mono.eq_id (ranks a)
  apply ranks.injective
  simpa [conjugate] using fixes

/-- A whole order is uniquely obtained by choosing its increasing order on s
and then permuting the s-letters, without moving any letter outside s. -/
noncomputable def relativeOrderEquiv (reference : Perm A) (s : Finset A) :
    ↥(agreeingPermutations reference s) × Perm s ≃ Perm A := by
  classical
  let extend : Perm s →* Perm A := Equiv.Perm.ofSubtype (p := fun a => a ∈ s)
  let mix (data : ↥(agreeingPermutations reference s) × Perm s) : Perm A :=
    (extend data.2).trans data.1.val
  refine Equiv.ofBijective mix ⟨?_, ?_⟩
  · rintro ⟨⟨q, hq⟩, u⟩ ⟨⟨q', hq'⟩, v⟩ same
    have good := mem_agreeingPermutations.1 hq
    have good' := mem_agreeingPermutations.1 hq'
    let w := u.symm.trans v
    have compareAt (x : A) : q (extend u x) = q' (extend v x) :=
      congrArg (fun key : Perm A => key x) same
    have onSubset (x : s) : q x = q' (w x) := by
      simpa only [extend, Equiv.Perm.ofSubtype_apply_coe, Equiv.apply_symm_apply, w, Equiv.trans_apply]
        using compareAt (u.symm x)
    have wFixed (x : s) : w x = x := by
      refine supported_permutation_rigid s reference w (fun a b ab => ?_) x
      apply (good' _ (w a).property _ (w b).property).2
      rw [← onSubset, ← onSubset]
      exact (good _ a.property _ b.property).1 ab
    have keyEq : q = q' := by
      ext x
      by_cases inSubset : x ∈ s
      · simpa only [wFixed] using onSubset ⟨x, inSubset⟩
      · simpa only [extend, Equiv.Perm.ofSubtype_apply_of_not_mem _ inSubset] using compareAt x
    have extendEq : extend u = extend v := by
      ext x
      apply q'.injective
      simpa only [keyEq] using compareAt x
    exact Prod.ext (Subtype.ext keyEq) (Equiv.Perm.ofSubtype_injective extendEq)
  · intro candidate
    let oldRank := restrictedRanks s reference
    let newRank := restrictedRanks s candidate
    let reorder : Perm s := newRank.trans oldRank.symm
    let normalized : Perm A := (extend reorder.symm).trans candidate
    have rankEq (a : s) : newRank (reorder.symm a) = oldRank a := by simp [reorder]
    have normalizedAgrees : OrderAgreement reference normalized s := by
      intro a ha b hb
      let x : s := ⟨a, ha⟩
      let y : s := ⟨b, hb⟩
      change reference x < reference y ↔ normalized x < normalized y
      change reference x < reference y ↔ candidate (extend reorder.symm x) <
        candidate (extend reorder.symm y)
      rw [show extend reorder.symm x = ↑(reorder.symm x) from Equiv.Perm.ofSubtype_apply_coe _ _,
        show extend reorder.symm y = ↑(reorder.symm y) from Equiv.Perm.ofSubtype_apply_coe _ _]
      calc
        reference x < reference y ↔ oldRank x < oldRank y :=
          (restrictedRanks_lt_iff s reference x y).symm
        _ ↔ newRank (reorder.symm x) < newRank (reorder.symm y) := by rw [rankEq, rankEq]
        _ ↔ candidate (reorder.symm x) < candidate (reorder.symm y) :=
          restrictedRanks_lt_iff s candidate _ _
    refine ⟨(⟨normalized, mem_agreeingPermutations.2 normalizedAgrees⟩, reorder), ?_⟩
    ext a
    change candidate (extend (reorder⁻¹) (extend reorder a)) = candidate a
    have cancel : extend (reorder⁻¹) * extend reorder = (1 : Perm A) := by
      rw [← map_mul, inv_mul_cancel, map_one]
    exact congrArg (fun f : Perm A => candidate (f a)) cancel

/-- Every specified relative order on s holds for exactly a fraction 1/(|s|!)
of the full permutations, stated without division. -/
theorem agreeingPermutations_card_mul (reference : Perm A) (s : Finset A) :
    (agreeingPermutations reference s).card * s.card.factorial = (Fintype.card A).factorial := by
  classical
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_perm] using
    Fintype.card_congr (relativeOrderEquiv reference s)

omit [LinearOrder A] in
private theorem commonOrderLength_comm {C D : Type*} [LT C] [LT D]
    (left : A → C) (right : A → D) : commonOrderLength left right = commonOrderLength right left := by
  apply le_antisymm
  · exact commonOrderLength_le fun s h => card_le_commonOrderLength
      (fun a ha b hb => (h a ha b hb).symm)
  · exact commonOrderLength_le fun s h => card_le_commonOrderLength
      (fun a ha b hb => (h a ha b hb).symm)

/-- Candidates ruled out by a common subsequence of length h with any
previously selected order. -/
noncomputable def forbiddenPermutations (prior : Finset (Perm A)) (h : ℕ) : Finset (Perm A) := by
  classical
  exact (prior.product (Finset.univ.powersetCard h)).biUnion
    fun witness => agreeingPermutations witness.1 witness.2

theorem mem_forbiddenPermutations {prior : Finset (Perm A)} {h : ℕ} {candidate : Perm A} :
    candidate ∈ forbiddenPermutations prior h ↔
      ∃ old ∈ prior, h ≤ commonOrderLength old candidate := by
  classical
  unfold forbiddenPermutations
  constructor
  · intro isBad
    obtain ⟨⟨old, s⟩, witness, agrees⟩ := Finset.mem_biUnion.1 isBad
    obtain ⟨oldChosen, setSize⟩ := Finset.mem_product.1 witness
    have size : s.card = h := (Finset.mem_powersetCard.1 setSize).2
    exact ⟨old, oldChosen, size ▸ card_le_commonOrderLength (mem_agreeingPermutations.1 agrees)⟩
  · rintro ⟨old, oldChosen, tooLong⟩
    obtain ⟨s, hs, size⟩ := exists_agreement_with_max_card (fun a => old a) (fun a => candidate a)
    obtain ⟨t, ht, tSize⟩ := Finset.exists_subset_card_eq (size.symm ▸ tooLong)
    have tAgrees : OrderAgreement old candidate t :=
      fun a ha b hb => hs a (ht ha) b (ht hb)
    exact Finset.mem_biUnion.2 ⟨(old, t), Finset.mem_product.2
      ⟨oldChosen, Finset.mem_powersetCard.2 ⟨Finset.subset_univ t, tSize⟩⟩,
      mem_agreeingPermutations.2 tAgrees⟩

/-- Finite union bound for the exact family of witnesses in §4.2. -/
theorem forbiddenPermutations_card_mul_le (prior : Finset (Perm A)) (h : ℕ) :
    (forbiddenPermutations prior h).card * h.factorial ≤
      prior.card * (Fintype.card A).choose h * (Fintype.card A).factorial := by
  classical
  let indices := prior.product ((Finset.univ : Finset A).powersetCard h)
  calc
    (forbiddenPermutations prior h).card * h.factorial ≤
        (∑ witness ∈ indices, (agreeingPermutations witness.1 witness.2).card) * h.factorial :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ witness ∈ indices, (agreeingPermutations witness.1 witness.2).card * h.factorial := by
      rw [Finset.sum_mul]
    _ = ∑ _ ∈ indices, (Fintype.card A).factorial := by
      apply Finset.sum_congr rfl
      intro witness member
      have setSize : witness.2.card = h :=
        (Finset.mem_powersetCard.1 (Finset.mem_product.1 member).2).2
      rw [← setSize, agreeingPermutations_card_mul]
    _ = prior.card * (Fintype.card A).choose h * (Fintype.card A).factorial := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul]
      have cardIndices : indices.card = prior.card * (Fintype.card A).choose h :=
        (Finset.card_product prior _).trans (by rw [Finset.card_powersetCard, Finset.card_univ])
      rw [cardIndices]

/-- Greedily extending the family is possible whenever the union bound is
strict. The h≤|A| hypothesis ensures an old order itself is rejected. -/
theorem exists_new_order (prior : Finset (Perm A)) {h : ℕ} (threshold : h ≤ Fintype.card A)
    (budget : prior.card * (Fintype.card A).choose h < h.factorial) :
    ∃ candidate ∉ prior, ∀ old ∈ prior, commonOrderLength old candidate < h := by
  classical
  have scaled : (forbiddenPermutations prior h).card * h.factorial <
      (Fintype.card A).factorial * h.factorial := by
    apply (forbiddenPermutations_card_mul_le prior h).trans_lt
    rw [Nat.mul_comm (Fintype.card A).factorial]
    exact Nat.mul_lt_mul_of_pos_right budget (Nat.factorial_pos _)
  have fewer : (forbiddenPermutations prior h).card < (Finset.univ : Finset (Perm A)).card := by
    rw [Finset.card_univ, Fintype.card_perm]
    exact Nat.lt_of_mul_lt_mul_right scaled
  obtain ⟨candidate, _, notForbidden⟩ := Finset.exists_mem_notMem_of_card_lt_card fewer
  have valid (old : Perm A) (chosen : old ∈ prior) : commonOrderLength old candidate < h :=
    lt_of_not_ge (fun long => notForbidden (mem_forbiddenPermutations.2 ⟨old, chosen, long⟩))
  refine ⟨candidate, ?_, valid⟩
  intro chosen
  have short := valid candidate chosen
  rw [commonOrderLength_refl] at short
  exact (not_lt_of_ge threshold) short

/-- The exact factorial criterion for the existence of m mutually low-LCS
orders on a finite ordered alphabet. -/
theorem exists_perm_family_of_factorial_budget {m h : ℕ} (threshold : h ≤ Fintype.card A)
    (budget : m * (Fintype.card A).choose h < h.factorial) :
    ∃ family : Finset (Perm A), family.card = m ∧
      ∀ u ∈ family, ∀ v ∈ family, u ≠ v → commonOrderLength u v < h := by
  classical
  induction m with
  | zero =>
      exact ⟨∅, rfl, by intro u hu; simp at hu⟩
  | succ m ih =>
      have smaller : m * (Fintype.card A).choose h < h.factorial :=
        (Nat.mul_le_mul_right _ (Nat.le_succ m)).trans_lt budget
      obtain ⟨family, size, pairwise⟩ := ih smaller
      have budgetAt : family.card * (Fintype.card A).choose h < h.factorial := by
        simpa only [size] using smaller
      obtain ⟨candidate, fresh, valid⟩ := exists_new_order family threshold budgetAt
      refine ⟨insert candidate family, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem fresh, size]
      · intro u hu v hv different
        rcases Finset.mem_insert.1 hu with huNew | huOld
        · rcases Finset.mem_insert.1 hv with hvNew | hvOld
          · exact (different (huNew.trans hvNew.symm)).elim
          · subst u
            rw [commonOrderLength_comm]
            exact valid v hvOld
        · rcases Finset.mem_insert.1 hv with hvNew | hvOld
          · subst v
            exact valid u huOld
          · exact pairwise u huOld v hvOld different

/-- Relabel the generic finite family as the exact field rank permutations
used by the polynomial table in §4.3. -/
theorem exists_field_order_family_of_factorial_budget {r m h : ℕ} [Fact r.Prime]
    (threshold : h ≤ r) (budget : m * r.choose h < h.factorial) :
    ∃ family : Fin m ↪ (ZMod r ≃ Fin r),
      ∀ u v, u ≠ v → commonOrderLength (family u) (family v) < h := by
  obtain ⟨family, size, pairwise⟩ := exists_perm_family_of_factorial_budget (A := Fin r)
    (by simpa only [Fintype.card_fin] using threshold)
    (by simpa only [Fintype.card_fin] using budget)
  let enumerate := (family.equivFinOfCardEq size).symm
  let renumber : ZMod r ≃ Fin r := (ZMod.finEquiv r).symm.toEquiv
  let relabel : Perm (Fin r) ↪ (ZMod r ≃ Fin r) :=
    ⟨fun key => renumber.trans key, by
      intro x y same
      apply Equiv.ext
      intro a
      simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using
        congrArg (fun f : ZMod r ≃ Fin r => f (renumber.symm a)) same⟩
  refine ⟨(enumerate.toEmbedding.trans (Function.Embedding.subtype _)).trans relabel, ?_⟩
  intro u v different
  change commonOrderLength (renumber.trans (enumerate u).val) (renumber.trans (enumerate v).val) < h
  change commonOrderLength ((enumerate u).val ∘ renumber) ((enumerate v).val ∘ renumber) < h
  rw [commonOrderLength_comp_equiv]
  exact pairwise _ (enumerate u).property _ (enumerate v).property
    (fun same => different (enumerate.injective (Subtype.ext same)))

end KiwiLean.R209
