module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerLinearActualGlobal

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped BigOperators Polynomial Classical

theorem loop_insert_rank {E : Type*} (M : Matroid E) {e : E} (he : M.IsLoop e) (U : Set E) :
    M.eRk (insert e U)=M.eRk U := by
  rw [←M.eRk_closure_eq (insert e U),M.closure_insert_eq_of_mem_closure (he.mem_closure U),
    M.eRk_closure_eq]

theorem loop_after_jump {E : Type*} (M : Matroid E) {e : E} (he : M.IsLoop e) (L : List E)
    (heL : e ∉ L) (i k : ℕ) (hk : k≤L.length) (hi : k ≤ i) :
    rankJump M (L.insertIdx k e) (i+1) = rankJump (M ＼ {e}) L i := by
  unfold rankJump
  change decide (M.eRk (insertedPrefix L e k (i+1)) <
    M.eRk (insertedPrefix L e k ((i+1)+1))) = _
  rw [insertedPrefix_after _ _ _ hk hi,insertedPrefix_after _ _ _ hk (by omega),
    loop_insert_rank M he,loop_insert_rank M he]
  have hn (j : ℕ) : e∉{x | x∈L.take j} := fun a => heL (List.mem_of_mem_take a)
  rw [delete_singleton_rank_eq M _ (hn i),delete_singleton_rank_eq M _ (hn (i+1))]

theorem loop_mark_jump {E : Type*} (M : Matroid E) {e : E} (he : M.IsLoop e) (L : List E)
    (k : ℕ) (hk : k≤L.length) : rankJump M (L.insertIdx k e) k = false := by
  unfold rankJump
  change decide (M.eRk (insertedPrefix L e k k) <
    M.eRk (insertedPrefix L e k (k+1))) = false
  rw [insertedPrefix_before _ _ _ le_rfl,insertedPrefix_after _ _ _ hk le_rfl,loop_insert_rank M he]
  simp

theorem linear_special_num {E : Type*} (M : Matroid E) {e : E} (L : List E) (heL : e ∉ L)
    (c : Bool) (hc : if c then M.IsColoop e else M.IsLoop e) (x : Fin L.length → ℝ)
    (w : ℝ) (d : ℕ) (k : Fin (L.length+1)) :
    let b (i : Fin L.length) := rankJump (M ＼ {e}) L i
    linearNumerator (fun (j : Fin (L.length+1)) => rankJump M (L.insertIdx k.val e) j.val)
        (@Fin.insertNth L.length (fun _ => ℝ) k w x) d =
      (if c then 1 else w) * quotientProduct b x *
        (((if c then 1+C (-w)*X else 1)*basisFactor b x).coeff d) := by
  intro b
  let B (i : Fin (L.length+1)) := rankJump M (L.insertIdx k.val e) i.val
  let z := @Fin.insertNth L.length (fun _ => ℝ) k w x
  have hz : ∀ i, z (k.succAbove i)=x i := @Fin.insertNth_apply_succAbove L.length (fun _ => ℝ) k w x
  have hzk : z k=w := @Fin.insertNth_apply_same L.length (fun _ => ℝ) k w x
  have hk : k.val≤L.length := by omega
  have col (h : c=true) : M.IsColoop e := by simpa [h] using hc
  have loop (h : c=false) : M.IsLoop e := by simpa [h] using hc
  have hmark : B k = c := by
    cases C : c
    · exact loop_mark_jump M (loop C) L k.val hk
    · apply (rankJump_mark_iff M L (col C).isNonloop k.val hk).mpr
      exact (col C).notMem_closure_of_notMem (fun H => heL (List.mem_of_mem_take H))
  have hold (i : Fin L.length) : B (k.succAbove i)=b i := by
    rw [show B (k.succAbove i)=rankJump M (L.insertIdx k.val e)
        (if i.val<k.val then i.val else i.val+1) by rw [←succAbove_position]]
    by_cases h : i.val<k.val
    · rw [ite_eq_left h]
      exact rankJump_before M L heL i.val k.val h
    · rw [ite_eq_right h]
      cases C : c
      · exact loop_after_jump M (loop C) L heL i.val k.val hk (by omega)
      · have H : M ／ {e} = M ＼ {e} :=
          M.contract_eq_delete_of_subset_coloops (singleton_subset_iff.mpr (col C))
        simpa [H,b] using rankJump_after M L heL (col C).isNonloop i.val k.val hk (by omega)
  change linearNumerator B z d = _
  rw [linearNumerator,basisFactor_insert k B z b x hold hz,
    quotientProduct_insert k B z b x hold hz,hmark,hzk]

#print axioms linear_special_num
end KiwiLean.Speyer.Structure
