module

public import KiwiLean.SpeyerP2aSupport.SpeyerGreedyRankInsert

@[expose] public section

open Set Matroid
namespace KiwiLean.Speyer

variable {E : Type*} (M : Matroid E) {e : E}

def listPrefix (L : List E) (i : ℕ) : Set E := {x | x ∈ L.take i}

theorem listPrefix_succ (L : List E) {i : ℕ} (hi : i < L.length) :
    listPrefix L (i+1) = insert L[i] (listPrefix L i) := by
  ext x
  change x ∈ L.take (i+1) ↔ x ∈ insert L[i] (listPrefix L i)
  rw [List.take_succ_eq_append_getElem hi]
  simp only [listPrefix, mem_ofPred_eq, List.mem_append, List.mem_singleton, Set.mem_insert_iff, or_comm]

/-- All rank-jump decisions of an inserted order, against the actual minor
matroids obtained by deleting and contracting its distinguished element. -/
theorem actual_greedy_order_insertions (L : List E) (he : M.IsNonloop e)
    (heC : ¬ M.IsColoop e) (hground : {x | x ∈ L} = M.E \ {e}) :
    ∃ j, 0 < j ∧ j ≤ L.length ∧
      (∀ i < L.length,
        rankJump (M ／ {e}) L i = ((i+1 != j) && rankJump (M ＼ {e}) L i)) ∧
      rankJump (M ＼ {e}) L (j-1) = true ∧
      (∀ k ≤ L.length,
        rankJump M (L.insertIdx k e) k = decide (k < j)) ∧
      (∀ k ≤ L.length, ∀ i < L.length,
        rankJump M (L.insertIdx k e) (if i < k then i else i+1) =
          if k < j then rankJump (M ／ {e}) L i else rankJump (M ＼ {e}) L i) := by
  classical
  have heL : e ∉ L := by
    intro h
    have H : e ∈ ({x | x ∈ L} : Set E) := h
    rw [hground] at H
    exact H.2 rfl
  have hn : ∀ i, e ∉ listPrefix L i := fun i h => heL (List.mem_of_mem_take (show e ∈ L.take i from h))
  have hs : e ∈ M.closure (listPrefix L L.length) := by
    have hc := (not_iff_not.mpr (M.isColoop_iff_notMem_closure_compl he.mem_ground)).mp heC
    simpa [listPrefix,hground] using hc
  obtain ⟨j,hj,hjl,hphase,hJ,hDj⟩ :=
    pivot_only_deleted_jump M he (listPrefix L) L.length
      (fun a b hab => List.take_subset_take_left L hab)
      (fun i => (L.take i).finite_toSet) hn (by ext x; simp [listPrefix]) hs
      (fun i hi => ⟨L[i],by
        have hx : L[i] ∈ ({x | x ∈ L} : Set E) := List.getElem_mem hi
        rw [hground] at hx
        exact hx.1,listPrefix_succ L hi⟩)
  have old (i : ℕ) (hi : i < L.length) :
      rankJump (M ／ {e}) L i = ((i+1 != j) && rankJump (M ＼ {e}) L i) := by
    apply Bool.eq_iff_iff.mpr
    simpa [rankJump,listPrefix] using hJ i hi
  refine ⟨j,hj,hjl,old,by simpa [rankJump,listPrefix,Nat.sub_add_cancel (show 1 ≤ j by omega)] using hDj,?_,?_⟩
  · intro k hk
    apply Bool.eq_iff_iff.mpr
    rw [rankJump_mark_iff M L he k hk,decide_eq_true_eq]
    exact (not_congr (hphase k)).trans (not_le)
  · intro k hk i hi
    by_cases hki : i < k
    · rw [ite_eq_left hki, rankJump_before M L heL i k hki]
      split
      · rename_i hkj
        rw [old i hi]
        have hne : i+1 ≠ j := by omega
        simp [hne]
      · rfl
    · rw [ite_eq_right hki, rankJump_after M L heL he i k hk (by omega)]
      split
      · rfl
      · rename_i hkj
        rw [old i hi]
        have hne : i+1 ≠ j := by omega
        simp [hne]

/-- A non-coloop appearing last in a complete old traversal contributes a
quotient root: it cannot raise rank at this position. -/
theorem last_rankJump_false (L : List E) {i : ℕ} (hi : i < L.length)
    (hcompl : listPrefix L i = M.E \ {L[i]})
    (hx : L[i] ∈ M.E) (hc : ¬ M.IsColoop L[i]) :
    rankJump M L i = false := by
  have H := (not_iff_not.mpr (M.isColoop_iff_notMem_closure_compl hx)).mp hc
  have hspan : L[i] ∈ M.closure (listPrefix L i) := by simpa [hcompl] using H
  have hr : M.eRk (listPrefix L (i+1)) = M.eRk (listPrefix L i) := by
    rw [listPrefix_succ L hi, ← M.eRk_closure_eq (insert L[i] (listPrefix L i)),
      M.closure_insert_eq_of_mem_closure hspan, M.eRk_closure_eq]
  unfold rankJump
  change decide (M.eRk (listPrefix L i) < M.eRk (listPrefix L (i+1))) = false
  rw [hr]
  simp


theorem last_prefix_is_complement (L : List E) {S : Set E} {i : ℕ}
    (hi : i < L.length) (hLast : i+1 = L.length) (hnd : L.Nodup)
    (hS : {x | x ∈ L} = S) : listPrefix L i = S \ {L[i]} := by
  classical
  have H := listPrefix_succ L hi
  rw [hLast] at H
  have H' : S = insert L[i] (listPrefix L i) := by simpa [listPrefix,hS] using H
  have hk : L[i] ∉ listPrefix L i := by
    intro hm
    obtain ⟨j,hj,hji⟩ := List.mem_take_iff_getElem.mp (show L[i] ∈ L.take i from hm)
    have hji' := (List.nodup_iff_injective_get.mp hnd) (show L.get ⟨j,by omega⟩ = L.get ⟨i,hi⟩ from hji)
    have := congrArg Fin.val hji'
    change j = i at this
    omega
  rw [H',Set.insert_sdiff_self_of_notMem hk]

/-- The last old root is in the quotient of the contraction when the
original matroid has no coloops. No hypothesis is made on deletion coloops. -/
theorem contracted_last_is_quotient (L : List E) {i : ℕ} (hi : i < L.length)
    (hLast : i+1 = L.length) (hnd : L.Nodup)
    (hS : {x | x ∈ L} = M.E \ {e}) (hC : M.coloops = ∅) :
    rankJump (M ／ {e}) L i = false := by
  have hh : {x | x ∈ L} = (M ／ {e}).E := by rw [hS,Matroid.contract_ground]
  apply last_rankJump_false (M ／ {e}) L hi (last_prefix_is_complement L hi hLast hnd hh)
  · rw [← hh]
    exact List.getElem_mem hi
  · intro hc
    have H : L[i] ∈ (M ／ {e}).coloops := hc
    rw [M.contract_coloops_eq,hC] at H
    exact H.1

#print axioms actual_greedy_order_insertions
#print axioms contracted_last_is_quotient
end KiwiLean.Speyer
