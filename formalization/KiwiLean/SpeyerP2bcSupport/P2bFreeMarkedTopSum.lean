module

public import KiwiLean.SpeyerP2bcSupport.P2bInteriorActiveLattice
public import KiwiLean.SpeyerP2bcSupport.P2bRankTopComplete

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set Polynomial
open scoped Classical BigOperators Polynomial
variable {E : Type} [Fintype E]

theorem freeMarked_rankTop_interior_sum (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hg : N.E=univ) (hAll : C (univ : Set E))
    (hN : ∀ i,N.IsNonloop i) (hpos : 0<zRank N univ) (hsize : 2≤Fintype.card (Option E)) :
    let P := matroidBasePolytope (freeMarked N)
    let L := fun F : {G : Set E // C G} => freeMarkedHyperCut N F.val
    let I := signedActiveLabels P L
    let finiteI : Finite I := by dsimp [I,signedActiveLabels]; infer_instance
    let inst : Fintype I := Fintype.ofFinite I
    ∃ Q : I→Matroid (Option E),
      (∀ i, (Q i).E=univ ∧ cleanGround (Q i) ∧ matroidBasePolytope (Q i)=closedActiveFace P L i.val) ∧
      (∀ i,(Q i).eRank.toNat=(freeMarked N).eRank.toNat) ∧
      Cells.rankTop (freeMarked N)=∑ i, Cells.rankTop (Q i) := by
  classical
  let P := matroidBasePolytope (freeMarked N)
  let L := fun F : {G : Set E // C G} => freeMarkedHyperCut N F.val
  let I := signedActiveLabels P L
  let finite : Finite I := by dsimp [I,signedActiveLabels,L]; infer_instance
  let inst : Fintype I := Fintype.ofFinite I
  change ∃ Q : I→Matroid (Option E),
    (∀ i, (Q i).E=univ ∧ cleanGround (Q i) ∧ matroidBasePolytope (Q i)=closedActiveFace P L i.val) ∧
    (∀ i,(Q i).eRank.toNat=(freeMarked N).eRank.toNat) ∧
    Cells.rankTop (freeMarked N)=∑ i, Cells.rankTop (Q i)
  obtain ⟨Q,hQ,hEq⟩ := freeMarked_actualG_interior_sum N C cut hg hAll
    (freeMarked_clean_of_loopless N hg hN hpos) hsize
  have rank (i : I) : (Q i).eRank.toNat=(freeMarked N).eRank.toNat := by
    obtain ⟨B,hB⟩ := (Q i).exists_isBase
    have H := baseVector_mem_polytope_iff.mpr hB
    rw [(hQ i).2.2] at H
    have hb := baseVector_mem_polytope_iff.mp H.1
    exact congrArg ENat.toNat (hB.encard_eq_eRank.symm.trans hb.encard_eq_eRank)
  refine ⟨Q,hQ,rank,?_⟩
  simp only [Cells.rankTop,rank,←finsetSum_coeff]
  exact congrArg (fun p : ℝ[X]=>p.coeff (freeMarked N).eRank.toNat) hEq

#print axioms freeMarked_rankTop_interior_sum
end KiwiLean.Speyer.Structure.Penultimate
