module

public import KiwiLean.SpeyerP2bcSupport.P2bZeroFaceProduct
public import KiwiLean.SpeyerP2bcSupport.P2bRankTopComplete

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set Polynomial
open scoped Classical Polynomial BigOperators
variable {E : Type*} [Finite E]

omit [Finite E] in
theorem restrict_disjointSum_left_explicit (M N : Matroid E) (hd : Disjoint M.E N.E) :
    (M.disjointSum N hd) ↾ M.E=M := by
  apply Matroid.ext_indep
  · rw [restrict_ground_eq]
  · intro I hI
    change I⊆M.E at hI
    rw [restrict_indep_iff,disjointSum_indep_iff]
    have H : I∩N.E=∅ := Set.disjoint_iff_inter_eq_empty.mp (hd.mono_left hI)
    rw [inter_eq_left.mpr hI,H]
    simp [hI,hI.trans subset_union_left]

omit [Finite E] in
theorem restrict_disjointSum_right_explicit (M N : Matroid E) (hd : Disjoint M.E N.E) :
    (M.disjointSum N hd) ↾ N.E=N := by
  rw [disjointSum_comm]
  exact restrict_disjointSum_left_explicit N M hd.symm

theorem rankTop_disjointSum_clean_explicit (M N : Matroid E) (hd : Disjoint M.E N.E)
    (hM : M.E.Nonempty) (hN : N.E.Nonempty) (hc : cleanGround (M.disjointSum N hd)) :
    Cells.rankTop (M.disjointSum N hd)=Cells.rankTop M*Cells.rankTop N := by
  let Q := M.disjointSum N hd
  have E' : Q.E=M.E∪N.E := disjointSum_ground_eq
  have H (U : Set E) (hU : Q.IsBase U) : zCard (U∩M.E)=zRank M M.E := by
    exact (zRank_eq_zCard_of_basis ((disjointSum_isBase_iff.mp hU).1).isBasis_ground).symm
  have K : Q.E\M.E=N.E := by
    rw [E']
    ext i
    have H := (Set.disjoint_left.mp hd : ∀ ⦃a⦄, a∈M.E→a∉N.E) (a:=i)
    simp only [mem_sdiff,mem_union]
    tauto
  have rs := rankSplit_of_constant_base_inter Q (E' ▸ subset_union_left) hM (K ▸ hN) H
  rw [K] at rs
  have rr : M.eRank.toNat+N.eRank.toNat=Q.eRank.toNat := by
    have L := rs.2.2.2.2
    have M0 : zRank Q M.E=zRank M M.E := by
      have hh := congrArg (fun (R : Matroid E)=>zRank R M.E)
        (restrict_disjointSum_left_explicit M N hd)
      simpa [zRank,restrict_eRk_eq _ Subset.rfl] using hh
    have N0 : zRank Q N.E=zRank N N.E := by
      have hh := congrArg (fun (R : Matroid E)=>zRank R N.E)
        (restrict_disjointSum_right_explicit M N hd)
      simpa [zRank,restrict_eRk_eq _ Subset.rfl] using hh
    rw [M0,N0] at L
    unfold zRank at L
    simp only [eRk_ground] at L
    omega
  change Cells.rankTop Q=_
  rw [Cells.rankTop,actualG_rankSplit rs hc,
      restrict_disjointSum_left_explicit M N hd,restrict_disjointSum_right_explicit M N hd,←rr]
  exact coeff_mul_add_eq_of_natDegree_le (natDegree_le_iff_coeff_eq_zero.mpr
    (fun _ hi=>Cells.actualG_coeff_zero_above_rank M hi)) (natDegree_le_iff_coeff_eq_zero.mpr
    (fun _ hi=>Cells.actualG_coeff_zero_above_rank N hi))

#print axioms rankTop_disjointSum_clean_explicit
end KiwiLean.Speyer.Structure.Penultimate
