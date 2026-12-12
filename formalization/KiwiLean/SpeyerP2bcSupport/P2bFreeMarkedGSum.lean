module

public import KiwiLean.SpeyerP2bcSupport.P2bGValuationGeneral

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set Polynomial
open scoped Classical BigOperators Polynomial
variable {E : Type} [Fintype E]

theorem freeMarked_actualG_interior_sum (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hg : N.E=univ) (hAll : C (univ : Set E))
    (hClean : cleanGround (freeMarked N)) (hsize : 2≤Fintype.card (Option E)) :
    let P := matroidBasePolytope (freeMarked N)
    let L := fun F : {G : Set E // C G} => freeMarkedHyperCut N F.val
    let I := signedActiveLabels P L
    let finiteI : Finite I := by dsimp [I,signedActiveLabels]; infer_instance
    let inst : Fintype I := Fintype.ofFinite I
    ∃ Q : I→Matroid (Option E),
      (∀ i, (Q i).E=univ ∧ cleanGround (Q i) ∧ matroidBasePolytope (Q i)=closedActiveFace P L i.val) ∧
      actualG (freeMarked N)=∑ i, actualG (Q i) := by
  classical
  let P := matroidBasePolytope (freeMarked N)
  let L := fun F : {G : Set E // C G} => freeMarkedHyperCut N F.val
  let I := signedActiveLabels P L
  let finite : Finite I := by dsimp [I,signedActiveLabels,L]; infer_instance
  let inst : Fintype I := Fintype.ofFinite I
  change ∃ Q : I→Matroid (Option E),
      (∀ i, (Q i).E=univ ∧ cleanGround (Q i) ∧ matroidBasePolytope (Q i)=closedActiveFace P L i.val) ∧
      actualG (freeMarked N)=∑ i, actualG (Q i)
  choose Q hQ using freeMarked_faces_are_clean_matroids N C cut hg hAll hClean
  refine ⟨Q,hQ,?_⟩
  apply actualG_signed_indicator_valuation_general (freeMarked N) (capMarkMatroid_ground _ _ _) Q
    (fun i=>(hQ i).1) hsize hClean (fun i=>(hQ i).2.1)
  intro x
  have H := freeMarked_signed_interior_faces N C hAll x
  change indicator P x=∑ i : I, (-1:ℚ)^(polyDim P+polyDim (closedActiveFace P L i.val))*
    indicator (closedActiveFace P L i.val) x at H
  rw [H]
  apply Finset.sum_congr rfl
  intro i _
  rw [←(hQ i).2.2]
  congr 1
  have p := basePolyDirection_finrank (freeMarked N) (capMarkMatroid_ground _ _ _)
  have q := basePolyDirection_finrank (Q i) (hQ i).1
  change (-1:ℚ)^(Module.finrank ℝ (basePolyDirection (freeMarked N))+
    Module.finrank ℝ (basePolyDirection (Q i)))=_
  have he : Module.finrank ℝ (basePolyDirection (freeMarked N))+Module.finrank ℝ (basePolyDirection (Q i))+
      (circuitComponentCount (freeMarked N)+circuitComponentCount (Q i))=
      Fintype.card (Option E)+Fintype.card (Option E) := by omega
  have T (k : ℕ) : (-1:ℚ)^(k+k)=1 := by rw [←two_mul,pow_mul]; norm_num
  have e := congrArg (fun a : ℕ => (-1:ℚ)^a) he
  rw [pow_add,T] at e
  have ee := congrArg (fun z : ℚ=>z*(-1:ℚ)^(circuitComponentCount (freeMarked N)+circuitComponentCount (Q i))) e
  rw [mul_assoc,←pow_add,T,mul_one,one_mul] at ee
  exact ee

#print axioms freeMarked_actualG_interior_sum
end KiwiLean.Speyer.Structure.Penultimate
