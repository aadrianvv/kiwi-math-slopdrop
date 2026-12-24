module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverChartLift
public import KiwiLean.SpeyerP2bcSupport.P2cTwoSumActual
public import KiwiLean.SpeyerP2bcSupport.P2bReserveChartTransport

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set Polynomial
open scoped Classical BigOperators

theorem circuitComponentCount_mapEmbedding_exact {D E : Type} [Fintype D] [Fintype E]
    (M : Matroid D) (f : D ↪ E) :
    circuitComponentCount (M.mapEmbedding f)=circuitComponentCount M := by
  let N := M.mapEmbedding f
  have nfg : N.E=f '' M.E := rfl
  let a (i : M.E) : N.E := ⟨f i,nfg.symm ▸ mem_image_of_mem f i.property⟩
  have inj : Function.Injective a := fun x y h=>Subtype.ext (f.injective (congrArg Subtype.val h))
  have sur : Function.Surjective a := by
    intro x
    have H : x.val ∈ f '' M.E := nfg ▸ x.property
    obtain ⟨i,hi,hx⟩ := H
    exact ⟨⟨i,hi⟩,Subtype.ext hx⟩
  let A := Equiv.ofBijective a ⟨inj,sur⟩
  have cM : N.comap f=M := comap_map f.injective
  have H (x y : M.E) : (circuitSetoid M).r x y ↔ (circuitSetoid N).r (A x) (A y) := by
    change (x=y ∨ ∃ C,M.IsCircuit C ∧ x.val∈C ∧ y.val∈C) ↔
      (a x=a y ∨ ∃ C,N.IsCircuit C ∧ f x.val∈C ∧ f y.val∈C)
    refine or_congr inj.eq_iff.symm ?_
    constructor
    · rintro ⟨C,hC,hx,hy⟩
      exact ⟨f '' C,(chart_image_circuit_iff N f f.injective C).mp (cM.symm ▸ hC),
        mem_image_of_mem f hx,mem_image_of_mem f hy⟩
    · rintro ⟨C,hC,hx,hy⟩
      have E' : f '' (f ⁻¹' C)=C :=
        image_preimage_eq_of_subset (hC.subset_ground.trans (nfg ▸ image_subset_range _ _))
      have K : (N.comap f).IsCircuit (f ⁻¹' C) := (chart_image_circuit_iff N f f.injective _).mpr (E'.symm ▸ hC)
      exact ⟨f ⁻¹' C,cM ▸ K,hx,hy⟩
  exact (Nat.card_congr (Quotient.congr A H)).symm

theorem rankTop_mapEmbedding_all_clean {D E : Type} [Fintype D] [Fintype E]
    (M : Matroid D) (f : D ↪ E) (hc : cleanGround M) :
    rankTop (M.mapEmbedding f)=rankTop M := by
  let N := M.mapEmbedding f
  have ng : N.E=f '' M.E := rfl
  have nR : N.eRank=M.eRank := by
    rw [←eRk_ground,ng,←eRk_ground]
    exact M.eRk_map f.injective.injOn Subset.rfl
  by_cases ne : M.E.Nonempty
  · have size := cleanGround_size_two hc ne
    let n := M.E.ncard-2
    obtain ⟨a,ha,haR⟩ := ground_chart_exists M n (by dsimp [n]; omega)
    let b := f ∘ a
    have hb : Function.Injective b := f.injective.comp ha
    have hbR : range b=N.E := by rw [show b=f ∘ a from rfl,range_comp,haR,ng]
    have hN := clean_mapEmbedding M f hc
    have e : N.comap b=M.comap a := by
      have g₁ := chart_ground N b hbR
      have g₂ := chart_ground M a haR
      apply matroid_eq_of_zRanks (g₁.trans g₂.symm)
      intro U _
      simp only [zRank,eRk_comap]
      rw [show b '' U = f '' (a '' U) by rw [image_image]; rfl]
      have hU : a '' U⊆M.E := by rw [←haR]; exact image_subset_range _ _
      exact congrArg (fun x : ℕ∞ => (x.toNat : ℤ)) (M.eRk_map f.injective.injOn hU)
    have hh : actualH N=actualH M := by
      calc
        actualH N = actualH (N.comap b) := (actualH_chart_eq N b hb hbR hN).symm
        _ = actualH (M.comap a) := congrArg actualH e
        _ = actualH M := actualH_chart_eq M a ha haR hc
    have nne : N.E.Nonempty := ng.symm ▸ ne.image f
    change rankTop N=_
    rw [rankTop,rankTop,actualG,actualG,ite_eq_right nne.ne_empty,ite_eq_right ne.ne_empty,
      ite_eq_left hN,ite_eq_left hc,circuitComponentCount_mapEmbedding_exact M f,hh,nR]
  · have hM : M.E=∅ := not_nonempty_iff_eq_empty.mp ne
    have hN : N.E=∅ := by simp [ng,hM]
    change rankTop N=_
    simp [rankTop,actualG,hM,hN,nR]

#print axioms rankTop_mapEmbedding_all_clean
end KiwiLean.Speyer.Structure.Cells
