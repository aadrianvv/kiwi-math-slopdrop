import KiwiLean.S0047.FiniteTwistCatalogue
import KiwiLean.S0047.FiniteRadiusResidual

/-! Eliminating narrow targets from the remaining simultaneous tests. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram ColumnLR Contraction Shape
set_option maxHeartbeats 1500000

def TwistResidual (k : ℕ) : Prop :=
  ∀ s : Fin 49, k < (stripIndex s).val → Eligible (stripIndex s) → (stripIndex s).val+10 ≠ 61 →
    ∀ (a : Tableau ((stripIndex s).val+10) (finiteSource (stripIndex s)))
      {μ : YoungDiagram} (t : Tableau ((stripIndex s).val+10) μ),
    ExteriorRequired μ → 7 ≤ μ.colLen 0 → μ.colLen 0 ≤ (stripIndex s).val+6 →
    μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s →
    (∀ p : Fin 23, triIndex p = stripIndex s → μ.rowLen 0 < max 2 (μ.rowLen 1)+triGap p) →
    ¬ HasTransfer (stripIndex s) μ → AvoidsRectangles (stripIndex s) μ →
    AvoidsRoutes (stripIndex s) μ →
    ¬ Twist.Small ((stripIndex s).val+10) (μ.rowLen 0) (μ.rowLen 1) →
    (∀ z ∈ Twist.catalogue, z.index = stripIndex s → ¬ z.Hit μ.rowLens) →
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
open Twist in
theorem Twist.narrow {i : Fin 55} (lo : 16 ≤ i.val) (active : Eligible i) (other : i.val+10 ≠ 61)
    {μ : YoungDiagram} (t : Tableau (i.val+10) μ) (height : 7 ≤ μ.colLen 0)
    (wide : 2 ≤ μ.rowLen 0) (small : Small (i.val+10) (μ.rowLen 0) (μ.rowLen 1)) :
    Both (finiteSource i) μ := by
  obtain ⟨z,h,rfl⟩ := List.mem_map.mp (accounted i lo active other)
  apply Scheme.signed (all_valid z h) _ height wide
  · obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ μ.colLen 0)
    unfold YoungDiagram.rowLens
    rw [E,List.range_add,List.map_append,List.map_map]
    exact Or.inl small
  simpa using (Fintype.card_congr t).symm

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem radii_of_twist {k : ℕ} (start : 15 ≤ k) (rest : TwistResidual k) : RadiusResidual k := by
  intro s hi active other a μ t req height tall thin small noShift noRect noRoute
  have pos : 0 < μ.rowLen 0 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 0 < μ.colLen 0))
  have wide : 2 ≤ μ.rowLen 0 := by unfold ExteriorRequired at req;omega
  by_cases narrow : Twist.Small ((stripIndex s).val+10) (μ.rowLen 0) (μ.rowLen 1)
  · have H := Twist.narrow (by omega) active other t height wide narrow
    exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩
  by_cases uncovered : ∀ z ∈ Twist.catalogue, z.index = stripIndex s → ¬ z.Hit μ.rowLens
  · exact rest s hi active other a t req height tall thin small noShift noRect noRoute narrow uncovered
  push Not at uncovered
  obtain ⟨z,h,eq,hit⟩ := uncovered
  have mass : μ.card = (stripIndex s).val+10 := by simpa using (Fintype.card_congr t).symm
  have H := Twist.Scheme.signed (Twist.all_valid z h) (by rwa [eq]) height wide hit
  rw [eq] at H
  exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩

theorem from_twist_twenty_five (rest : TwistResidual 15) (n : ℕ) (hn : 15 ≤ n) : Goal n :=
  from_radii_twenty_five (radii_of_twist (by decide) rest) n hn

#print axioms Twist.narrow
#print axioms from_twist_twenty_five
end
end KiwiLean.S0047.FiniteCore
