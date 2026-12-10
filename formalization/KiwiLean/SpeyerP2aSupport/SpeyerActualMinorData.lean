module

public import KiwiLean.SpeyerP2aSupport.SpeyerActualQuadraticGlobal
public import KiwiLean.SpeyerP2aSupport.SpeyerQuadraticInduction

@[expose] public section

open Set Matroid Polynomial
open scoped BigOperators
namespace KiwiLean.Speyer

theorem connected_nonloop_and_noncoloop {E : Type*} (M : Matroid E)
    (hM : CircuitConnected M) (hsize : 1 < M.E.ncard) {e : E} (he : e ∈ M.E) :
    M.IsNonloop e ∧ ¬ M.IsColoop e := by
  obtain ⟨x,hx,hxe⟩ := Set.exists_ne_of_one_lt_ncard hsize e
  obtain ⟨C,hC,heC,hxC⟩ := hM e he x hx hxe.symm
  constructor
  · rw [← M.not_isLoop_iff he]
    intro H
    exact H.notMem_of_indep (hC.sdiff_singleton_indep hxC) ⟨heC,hxe.symm⟩
  · intro H
    exact H.notMem_isCircuit hC heC

theorem connected_no_coloops {E : Type*} (M : Matroid E)
    (hM : CircuitConnected M) (hsize : 1 < M.E.ncard) : M.coloops = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro e h
  have he : M.IsColoop e := h
  exact (connected_nonloop_and_noncoloop M hM hsize he.mem_ground).2 he

noncomputable def matroidRankNat {E : Type*} (M : Matroid E) : ℕ := M.eRank.toNat

theorem true_minor_ranks {E : Type*} [Finite E] (M : Matroid E) {e : E}
    (he : M.IsNonloop e) (hC : ¬ M.IsColoop e) :
    matroidRankNat (M ＼ {e}) = matroidRankNat M ∧
    matroidRankNat (M ／ {e}) + 1 = matroidRankNat M := by
  let S := M.E \ {e}
  have heS : e ∉ S := by simp [S]
  have hspan : e ∈ M.closure S := by
    simpa [S] using (not_iff_not.mpr (M.isColoop_iff_notMem_closure_compl he.mem_ground)).mp hC
  have hES : insert e S = M.E := by dsimp only [S]; rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem he.mem_ground]
  have H := contract_singleton_rank_add_one M he S heS
  have HH := (pivot_prefix_rank M he S heS).1 hspan
  have hK : (M ／ {e}).eRk S = (M ／ {e}).eRank := by
    rw [← (M ／ {e}).eRk_ground,Matroid.contract_ground]
  have hD : (M ＼ {e}).eRk S = (M ＼ {e}).eRank := by
    rw [← (M ＼ {e}).eRk_ground,Matroid.delete_ground]
  rw [hK,hES,Matroid.eRk_ground] at H
  rw [hK,hD,H] at HH
  have hfin : (M ／ {e}).eRank ≠ ⊤ := by
    rw [Matroid.eRank_def]
    exact ((M ／ {e}).isRkFinite_of_finite (Set.toFinite _)).eRk_lt_top.ne
  exact ⟨congrArg ENat.toNat HH.symm, by
    have H' := congrArg ENat.toNat H
    simpa [matroidRankNat,ENat.toNat_add hfin (show (1:ℕ∞) ≠ ⊤ by simp)] using H'⟩

theorem enumerate_ground_from_mark {E : Type*} [Finite E] (M : Matroid E) {e : E}
    (he : e ∈ M.E) (n : ℕ) (hn : M.E.ncard = n+2) :
    ∃ f : Fin (n+2) → E, Function.Injective f ∧ Set.range f = M.E ∧ f 0 = e := by
  classical
  let : Fintype M.E := Fintype.ofFinite _
  have hF : Fintype.card M.E = n+2 := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,hn]
  let a := (Fintype.equivFinOfCardEq hF).symm
  let p : Fin (n+2) := a.symm ⟨e,he⟩
  let v : Fin (n+2) ≃ M.E := (Equiv.swap 0 p).trans a
  refine ⟨fun i => (v i).val, Subtype.val_injective.comp v.injective, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (v i).property
    · intro hx
      obtain ⟨i,hi⟩ := v.surjective ⟨x,hx⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  · change (a (Equiv.swap 0 p 0)).val = e
    rw [Equiv.swap_apply_left]
    exact congrArg Subtype.val (a.apply_symm_apply ⟨e,he⟩)

#print axioms true_minor_ranks
#print axioms enumerate_ground_from_mark
end KiwiLean.Speyer
