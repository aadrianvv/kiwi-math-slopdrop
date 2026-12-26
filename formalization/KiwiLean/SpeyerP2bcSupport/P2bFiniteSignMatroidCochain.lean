module

public import Mathlib.Combinatorics.Matroid.Minor.Delete
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignSplitAssemble
public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignColoop

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Matroid Set
open scoped Classical BigOperators
variable {E : Type*} [DecidableEq E]

def concentratedCochain (F : Finset E → Prop)
    (down : ∀ {S T}, T ⊆ S → F S → F T) (r : ℕ) : Prop :=
  (r ≠ 0 → (faceCochainD F down 0).ker=⊥) ∧
  ∀ n : ℕ, n+1 ≠ r → (faceCochainD F down n).range = (faceCochainD F down (n+1)).ker

theorem concentratedCochain_step {F : Finset E → Prop}
    (down : ∀ {S T}, T ⊆ S → F S → F T) (e : E) (r : ℕ)
    (d : concentratedCochain (deleteFaces F e) (deleteFaces_down down) (r+1))
    (c : concentratedCochain (contractFaces F e) (contractFaces_down down) r) :
    concentratedCochain F down (r+1) := by
  refine ⟨fun h=>faceExact_of_split_zero down e (d.1 h),?_⟩
  intro n hn
  cases n with
  | zero =>
    exact faceExact_of_split_one down e (d.2 0 hn) (c.1 (by omega))
  | succ n =>
    exact faceExact_of_split_positive down e n (d.2 (n+1) hn) (c.2 n (by omega))

def indepFaces (M : Matroid E) (S : Finset E) : Prop := M.Indep (S : Set E)

omit [DecidableEq E] in
theorem indepFaces_down (M : Matroid E) {S T : Finset E} (h : T⊆S)
    (hS : indepFaces M S) : indepFaces M T := hS.subset h

omit [DecidableEq E] in
theorem deleteFaces_indep (M : Matroid E) (e : E) :
    deleteFaces (indepFaces M) e = indepFaces (M ＼ {e}) := by
  funext S; apply propext
  simp [deleteFaces,indepFaces,Matroid.delete_indep_iff,Set.disjoint_singleton_right]

theorem contractFaces_indep (M : Matroid E) {e : E} (he : M.IsNonloop e) :
    contractFaces (indepFaces M) e = indepFaces (M ／ {e}) := by
  funext S; apply propext
  simp [contractFaces,indepFaces,he.contractElem_indep_iff,and_comm]

omit [DecidableEq E] in
theorem rankNat_from_base (M : Matroid E) {B : Set E} (hB : M.IsBase B) :
    M.eRank.toNat = B.ncard := by rw [←hB.encard_eq_eRank]; rfl

omit [DecidableEq E] in
theorem rankNat_delete_of_noncoloop (M : Matroid E) {e : E}
    (he : e ∈ M.E) (hc : ¬ M.IsColoop e) :
    (M ＼ {e}).eRank.toNat = M.eRank.toNat := by
  have H := hc
  rw [isColoop_iff_forall_mem_isBase] at H
  push Not at H
  obtain ⟨B,hB,heB⟩ := H
  have hD : Disjoint B ({e}:Set E) := Set.disjoint_singleton_right.mpr heB
  have S : ({e}:Set E)⊆M.E := Set.singleton_subset_iff.mpr he
  have hC : M.Coindep ({e}:Set E) := (coindep_iff_exists S).mpr
    ⟨B,hB,Set.subset_sdiff.mpr ⟨hB.subset_ground,hD⟩⟩
  exact (rankNat_from_base _ (hC.delete_isBase_iff.mpr ⟨hB,hD⟩)).trans
    (rankNat_from_base M hB).symm

omit [DecidableEq E] in
theorem rankNat_contract_of_nonloop [Finite E] (M : Matroid E) {e : E}
    (he : M.IsNonloop e) :
    (M ／ {e}).eRank.toNat + 1 = M.eRank.toNat := by
  obtain ⟨B,hB,heB⟩ := he.indep.exists_isBase_superset
  have H : e∈B := heB (Set.mem_singleton _)
  have hc : (M ／ {e}).IsBase (B\{e}) := by
    refine he.indep.contract_isBase_iff.mpr ⟨?_,Set.disjoint_sdiff_left⟩
    rwa [Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr H)]
  rw [rankNat_from_base _ hc,rankNat_from_base _ hB,Set.ncard_sdiff_singleton_add_one H]

theorem concentrated_transport {F G : Finset E → Prop} (h : F=G)
    (f : ∀ {S T}, T ⊆ S → F S → F T) (g : ∀ {S T}, T ⊆ S → G S → G T)
    (r : ℕ) : concentratedCochain F f r ↔ concentratedCochain G g r := by
  subst G
  rfl

theorem matroid_indep_cochains_concentrated [Finite E] (M : Matroid E) :
    concentratedCochain (indepFaces M) (indepFaces_down M) M.eRank.toNat := by
  refine WellFounded.induction (C := fun N : Matroid E => concentratedCochain (indepFaces N)
    (indepFaces_down N) N.eRank.toNat) (measure (fun (M : Matroid E)=>M.E.ncard)).wf M ?_
  intro N ih
  by_cases hn : ∃ e,N.IsNonloop e
  · obtain ⟨e,he⟩ := hn
    by_cases hc : N.IsColoop e
    · have hAdd (S : Finset E) (hS : indepFaces N S) : indepFaces N (insert e S) := by
        simpa [indepFaces] using hc.insert_indep_of_indep hS
      exact ⟨fun _=>coloop_cochains_exact_zero _ _ e hAdd,fun n _=>coloop_cochains_exact_positive _ _ e hAdd n⟩
    · have ht := Set.ncard_sdiff_singleton_lt_of_mem he.mem_ground
      have hD : (N ＼ {e}).E.ncard < N.E.ncard := by simpa [Matroid.delete_ground] using ht
      have hC : (N ／ {e}).E.ncard < N.E.ncard := by simpa [Matroid.contract_ground] using ht
      have D := ih (N ＼ {e}) hD
      have C := ih (N ／ {e}) hC
      rw [rankNat_delete_of_noncoloop N he.mem_ground hc,←rankNat_contract_of_nonloop N he] at D
      rw [←rankNat_contract_of_nonloop N he]
      exact concentratedCochain_step (indepFaces_down N) e _
        ((concentrated_transport (deleteFaces_indep N e) _ _ _).mpr D)
        ((concentrated_transport (contractFaces_indep N he) _ _ _).mpr C)
  · have emptyOfIndep (S : Set E) (h : N.Indep S) : S=∅ := by
      by_contra ht
      obtain ⟨i,hi⟩ := Set.nonempty_iff_ne_empty.mpr ht
      exact hn ⟨i,h.isNonloop_of_mem hi⟩
    have r0 : N.eRank.toNat = 0 := by
      obtain ⟨B,hB⟩ := N.exists_isBase
      rw [rankNat_from_base N hB,emptyOfIndep B hB.indep,Set.ncard_empty]
    refine ⟨fun h=>(h r0).elim,?_⟩
    intro n _
    have hz (x : FaceCochain (indepFaces N) (n+1)) : x=0 := by
      funext S
      have hS : (S.val : Set E) = ∅ := emptyOfIndep _ S.property.1
      have hF : S.val=∅ := by exact Finset.coe_eq_empty.mp hS
      have hcard := S.property.2
      rw [hF,Finset.card_empty] at hcard
      omega
    ext x
    rw [hz x]
    simp

#print axioms matroid_indep_cochains_concentrated
#print axioms concentratedCochain_step
#print axioms rankNat_contract_of_nonloop
end KiwiLean.Speyer.Structure.Cells
