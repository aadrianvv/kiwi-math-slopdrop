module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverEligibility

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators
variable {E : Type*} [Finite E]

theorem receiver_exterior_rank_ge (M : Matroid E) {F J D : Set E}
    (hF : F⊆M.E) (hJ : J⊆F) (hD : D⊆M.E\F) :
    zRank M (J∪D) ≥ zRank M J+zRank (M ／ F) D := by
  have inter : F∩(J∪D)=J := by
    ext x
    have H := @hJ x
    have K := @hD x
    simp only [mem_inter_iff,mem_union,mem_sdiff] at K ⊢
    tauto
  have union : F∪(J∪D)=D∪F := by
    ext x
    have H := @hJ x
    simp only [mem_union]
    tauto
  have hs := zRank_submod M F (J∪D)
  change zRank M (F∩(J∪D))+zRank M (F∪(J∪D))≤zRank M F+zRank M (J∪D) at hs
  rw [inter,union,←zRank_contract_add M hF hD] at hs
  omega

theorem receiver_pure_exterior_rank_strict (M : Matroid E) (hc : CircuitConnected M)
    {F D : Set E} (hF : F⊆M.E) (hFne : F.Nonempty) (hD : D⊆M.E\F) (hDne : D.Nonempty)
    (hDsplit : zRank (M ／ F) D+zRank (M ／ F) ((M.E\F)\D)=zRank (M ／ F) (M.E\F)) :
    zRank (M ／ F) D<zRank M D := by
  have rD : zRank (M ／ F) D≤zRank M D := by
    simpa [zRank] using receiver_exterior_rank_ge M hF (empty_subset F) hD
  refine lt_of_le_of_ne rD ?_
  intro eq
  have C : (M.E\F)\D⊆M.E\F := sdiff_subset
  have union : ((M.E\F)\D)∪F=M.E\D := by
    ext x
    have H := @hF x
    have K := @hD x
    simp only [mem_sdiff,mem_union] at K ⊢
    tauto
  have top : (M.E\F)∪F=M.E := sdiff_union_of_subset hF
  have rk := zRank_contract_add M hF C
  have rt := zRank_contract_add M hF (Subset.rfl : M.E\F⊆M.E\F)
  rw [union] at rk
  rw [top] at rt
  have Ne : (M.E\D).Nonempty := hFne.mono (fun _ hx=>⟨hF hx,fun hd=>(hD hd).2 hx⟩)
  apply (rankConnected_iff_circuitConnected M).mpr hc D (M.E\D)
  refine ⟨hDne,Ne,disjoint_sdiff_right,?_ ,?_⟩
  · rw [union_comm,sdiff_union_of_subset (hD.trans sdiff_subset)]
  · omega

theorem receiver_lift_strict_rank (M : Matroid E) (hc : CircuitConnected M)
    {F J D : Set E} (hF : F⊆M.E) (hFne : F.Nonempty) (hJ : J⊆F) (hD : D⊆M.E\F)
    (hne : (J∪D).Nonempty)
    (hDsplit : zRank (M ／ F) D+zRank (M ／ F) ((M.E\F)\D)=zRank (M ／ F) (M.E\F))
    (jrank : ℤ)
    (jstrict : J.Nonempty → jrank<zRank M J) (jzero : J=∅ → jrank=0) :
    jrank+zRank (M ／ F) D<zRank M (J∪D) := by
  by_cases h : J.Nonempty
  · have H := receiver_exterior_rank_ge M hF hJ hD
    have K := jstrict h
    omega
  · have eq := Set.not_nonempty_iff_eq_empty.mp h
    subst J
    simp only [empty_union] at hne ⊢
    rw [jzero rfl,zero_add]
    exact receiver_pure_exterior_rank_strict M hc hF hFne hD hne hDsplit

#print axioms receiver_lift_strict_rank
end KiwiLean.Speyer.Structure.Penultimate
