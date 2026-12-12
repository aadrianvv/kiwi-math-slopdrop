module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverExteriorBlocks

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E A : Type} [Fintype E] [Fintype A]

noncomputable def componentEmbedding (M : Matroid E) (f : E ↪ A) :
    TerminalIdx M ≃ TerminalIdx (M.mapEmbedding f) := by
  let N := M.mapEmbedding f
  have nfg : N.E=f '' M.E := rfl
  let a (i : M.E) : N.E := ⟨f i,nfg.symm ▸ mem_image_of_mem f i.property⟩
  have inj : Function.Injective a := fun x y h=>Subtype.ext (f.injective (congrArg Subtype.val h))
  have sur : Function.Surjective a := by
    intro x
    obtain ⟨i,hi,hx⟩ := (show x.val∈f '' M.E from nfg ▸ x.property)
    exact ⟨⟨i,hi⟩,Subtype.ext hx⟩
  let A' := Equiv.ofBijective a ⟨inj,sur⟩
  have cM : N.comap f=M := comap_map f.injective
  have H (x y : M.E) : (circuitSetoid M).r x y ↔ (circuitSetoid N).r (A' x) (A' y) := by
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
  exact Quotient.congr A' H

theorem componentEmbedding_mk (M : Matroid E) (f : E ↪ A) (x : M.E) :
    componentEmbedding M f (Quotient.mk _ x)=Quotient.mk _ ⟨f x,mem_image_of_mem f x.property⟩ := rfl

theorem terminalBlock_componentEmbedding (M : Matroid E) (f : E ↪ A) (i : TerminalIdx M) :
    terminalBlock (M.mapEmbedding f) (componentEmbedding M f i)=f '' terminalBlock M i := by
  ext a
  constructor
  · intro h
    obtain ⟨g,eq⟩ := h
    obtain ⟨x,hx,rfl⟩ := (show a∈f '' M.E from g)
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    apply (componentEmbedding M f).injective
    rw [componentEmbedding_mk]
    exact eq
  · rintro ⟨x,⟨hx,hi⟩,rfl⟩
    refine ⟨mem_image_of_mem f hx,?_⟩
    exact (componentEmbedding_mk M f ⟨x,hx⟩).symm.trans (congrArg (componentEmbedding M f) hi)

def AllPositiveComponents (M : Matroid E) : Prop :=
  ∀ q : TerminalIdx M, 0<zCard (terminalBlock M q)-2*zRank M (terminalBlock M q)

theorem allPositiveComponents_mapEmbedding (M : Matroid E) (f : E ↪ A) :
    AllPositiveComponents (M.mapEmbedding f) ↔ AllPositiveComponents M := by
  have eq (i : TerminalIdx M) :
      zCard (terminalBlock (M.mapEmbedding f) (componentEmbedding M f i))-
          2*zRank (M.mapEmbedding f) (terminalBlock (M.mapEmbedding f) (componentEmbedding M f i)) =
        zCard (terminalBlock M i)-2*zRank M (terminalBlock M i) := by
    rw [terminalBlock_componentEmbedding,zRank_mapEmbedding_image]
    simp [zCard_ncard,ncard_image_of_injective _ f.injective]
  exact ⟨fun h i=>eq i ▸ h (componentEmbedding M f i),fun h j=>by
    obtain ⟨i,rfl⟩ := (componentEmbedding M f).surjective j
    rw [eq]
    exact h i⟩

#print axioms allPositiveComponents_mapEmbedding
end KiwiLean.Speyer.Structure.Penultimate
