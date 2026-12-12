module

public import KiwiLean.SpeyerP2bcSupport.P2bReserveChartTransport

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem chart_activityOneSide_iff {n : ℕ} (M : Matroid E) (f : Fin n ↪ E)
    (hr : range f=M.E) (hN : ∀ i∈M.E,M.IsNonloop i)
    (hN' : ∀ i∈(M.comap f).E,(M.comap f).IsNonloop i)
    (w : E→ℝ) (hw : Function.Injective (baseScore w)) (side : Bool) (B : Set (Fin n)) :
    ActivityOneSide (M.comap f) (diagonalDilworth (M.comap f) hN') (baseScore (w ∘ f)) side B ↔
      ActivityOneSide M (diagonalDilworth M hN) (baseScore w) side (f '' B) := by
  let D := diagonalDilworth M hN
  let DC := diagonalDilworth (M.comap f) hN'
  have dc : DC=D.comap f := chart_dilworth_eq_comap M f hr hN hN'
  have base : DC.IsBase B ↔ D.IsBase (f '' B) := by
    rw [dc]; exact chart_image_base_iff D f f.injective hr B
  have E' (i : Fin n) : i∈DC.E\B ↔ f i∈D.E\(f '' B) := by
    simp [dc,comap_ground_eq,f.injective.mem_set_image]
  have C (i : Fin n) (hi : i∈DC.E\B) (hb : DC.IsBase B) :
      i∈initialDecomposition (M.comap f) (baseScore (w ∘ f)) (DC.fundCircuit i B) ↔
        f i∈initialDecomposition M (baseScore w) (D.fundCircuit (f i) (f '' B)) := by
    have H := chart_initialDecomposition_image M f f.injective w hw (DC.fundCircuit i B)
      (circuitDecomposition_nonempty (M.comap f) hN' (hb.fundCircuit_isCircuit hi.1 hi.2))
    have R : f '' DC.fundCircuit i B = D.fundCircuit (f i) (f '' B) :=
      by rw [dc]; exact chart_fundCircuit_image D f f.injective (dc ▸ hb) (dc ▸ hi.1) hi.2
    rw [R] at H
    rw [←H,f.injective.mem_set_image]
  constructor
  · intro h
    refine ⟨base.mp h.1,fun j hj=>?_⟩
    obtain ⟨i,rfl⟩ := hr.symm ▸ hj.1
    have hi := (E' i).mpr hj
    exact (C i hi h.1).symm.trans (h.2 i hi)
  · intro h
    have hb := base.mpr h.1
    exact ⟨hb,fun i hi=>(C i hi hb).trans (h.2 (f i) ((E' i).mp hi))⟩

noncomputable def chartOneSideEquiv {n : ℕ} (M : Matroid E) (f : Fin n ↪ E)
    (hr : range f=M.E) (hN : ∀ i∈M.E,M.IsNonloop i)
    (hN' : ∀ i∈(M.comap f).E,(M.comap f).IsNonloop i)
    (w : E→ℝ) (hw : Function.Injective (baseScore w)) (side : Bool) :
    oneSideBases (M.comap f) (diagonalDilworth (M.comap f) hN') (baseScore (w ∘ f)) side ≃
      oneSideBases M (diagonalDilworth M hN) (baseScore w) side := by
  have H := chart_activityOneSide_iff M f hr hN hN' w hw side
  have R (B : oneSideBases M (diagonalDilworth M hN) (baseScore w) side) : f '' (f ⁻¹' B.val)=B.val :=
    image_preimage_eq_of_subset (hr.symm ▸ B.2.1.subset_ground)
  refine ⟨fun B=>⟨f '' B.val,(H _).mp B.2⟩,fun B=>⟨f ⁻¹' B.val,(H _).mpr ((R B).symm ▸ B.2)⟩,
    fun B=>Subtype.ext (f.injective.preimage_image _),fun B=>Subtype.ext (R B)⟩

#print axioms chart_activityOneSide_iff
#print axioms chartOneSideEquiv
end KiwiLean.Speyer.Structure.Cells
