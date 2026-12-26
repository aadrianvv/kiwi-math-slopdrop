import KiwiLean.S0047.FiniteFourSeeds

/-! Every four-row target from degree 47 except possibly the equal
rectangles in degrees 48 and 52. The same test applies to selected
earlier witnesses whenever the first row accommodates the peak. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset

def FourIndex (i : Fin 55) := 36 ≤ i.val ∨ 28 ≤ i.val ∧ i.val%2 = 0
def peak (i : Fin 55) := readRow (finiteSourceRows i) 0

def FourData (i : Fin 55) :=
  ThreeFits i [3,2,1] ∧ ThreeFits i [4,3,2,1] ∧ PeakFits i [4,2,1,1] (peak i) ∧
  (37 ≤ i.val → 4*(peak i+1) ≤ i.val+10 ∧
    (4*(peak i+1) = i.val+10 → i.val = 38 ∨ i.val = 42))

instance (i : Fin 55) : Decidable (FourIndex i) := by unfold FourIndex;infer_instance
instance (i : Fin 55) : Decidable (FourData i) := by unfold FourData;infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem four_data : ∀ i : Fin 55, FourIndex i → FourData i := by decide +kernel

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem four_actual (i : Fin 55) (active : FourIndex i)
    {μ : YoungDiagram} (t : Tableau (i.val+10) μ)
    (height : μ.colLen 0 = 4) (room : μ.rowLen 3 = 1 ∨ peak i+2 ≤ μ.rowLen 0) :
    Both (finiteSource i) μ := by
  obtain ⟨A,B,C,_⟩ := four_data i active
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (3,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = i.val+10 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  have size : 38 ≤ i.val+10 := by unfold FourIndex at active;omega
  by_cases tall : 2 ≤ μ.rowLen 3
  · exact four_transfer four_rectangle le_rfl le_rfl le_rfl t height
      (by omega) (by omega) (by omega) tall (Or.inr ⟨_,C,by omega⟩)
  by_cases low : μ.rowLen 2 < μ.rowLen 1
  · exact four_transfer four_lower le_rfl (by decide) le_rfl t height
      (by omega) (by omega) (by omega) P (Or.inl ⟨A,by omega⟩)
  by_cases high : μ.rowLen 1+2 ≤ μ.rowLen 0
  · exact four_transfer four_upper (by decide) le_rfl le_rfl t height
      (by omega) (by omega) (by omega) P (Or.inl ⟨A,by omega⟩)
  exact four_transfer four_near le_rfl le_rfl (by decide) t height
    (by omega) (by omega) (by omega) P (Or.inl ⟨B,by omega⟩)

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem four_high (i : Fin 55) (active : 37 ≤ i.val)
    {μ : YoungDiagram} (t : Tableau (i.val+10) μ) (height : μ.colLen 0 = 4)
    (outside : (i.val = 38 ∨ i.val = 42) → μ.rowLen 3 < μ.rowLen 0) :
    Both (finiteSource i) μ := by
  have I : FourIndex i := Or.inl (by omega)
  obtain ⟨bound,equality⟩ := (four_data i I).2.2.2 active
  apply four_actual i I t height
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have card : μ.card = i.val+10 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  omega

#print axioms four_actual
#print axioms four_high
end
end KiwiLean.S0047.FiniteCore
