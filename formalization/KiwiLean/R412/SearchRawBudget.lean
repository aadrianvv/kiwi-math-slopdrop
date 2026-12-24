import KiwiLean.R412.SearchRowGeometry
import KiwiLean.R412.HaloBFS

/-! # The real size of the graph-derived directional preprocessor

These estimates hold on all rows, even those with contradictory seam guesses
or disconnected masked graphs. In particular a bad guess cannot cause a large
projection numerator. No real geometry and no LP oracle are assumptions. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Finset Stretch.Cone.Run
variable {h : ℕ} (b : Shape h) {X : Type} [Fintype X] [DecidableEq X]

/-- The clamped halo-metric row and projected half-integer can be evaluated
before interpreting geometrically what a guessed shape represents. -/
def radialAt (g : Adj X) (c : b.Clues X) (r : ℕ) (col : b.Points (X := X) → b.Palette)
    (e : b.Cells) (z : b.Points (X := X)) : ℚ :=
  let a := Sum.inr (b.pieceSources e)
  let u := Sum.inr (b.pieceTargets e)
  let d := haloTable (b.augmented g c) (b.maskFrom col e) r a
  ((d a z : ℚ) + d a u - d u z)/2

theorem boundedRank (g : Adj X) (a x : X) : rank g a x ≤ Fintype.card X := by
  let S := (range (Fintype.card X+1)).filter fun i => x ∈ ball g a i
  change least S ≤ _
  by_cases hn : S.Nonempty
  · rw [least,dite_eq_left hn]
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (S.min'_mem hn)).1)
  rw [least,dite_eq_right hn]
  exact Nat.zero_le _

variable (g : Adj X) (c : b.Clues X) (r : ℕ) (col : b.Points (X := X) → b.Palette)

/-- A signed numerator with fixed denominator 2. Hence `O(log(n+h))` bits
suffice for every scalar, not just ones found with a valid geometric guess. -/
theorem radialAt_halfInteger (e : b.Cells) (z : b.Points (X := X)) :
    ∃ k : ℤ, |k| ≤ 2*(Fintype.card (b.Points (X := X)) : ℤ) ∧
      b.radialAt g c r col e z = (k:ℚ)/2 := by
  let a : b.Points (X := X) := Sum.inr (b.pieceSources e)
  let v : b.Points (X := X) := Sum.inr (b.pieceTargets e)
  let d := haloTable (b.augmented g c) (b.maskFrom col e) r a
  have hd (x y : b.Points (X := X)) : d x y ≤ Fintype.card (b.Points (X := X)) :=
    boundedRank ..
  refine ⟨(d a z:ℤ) + d a v - d v z,?_,?_⟩
  · rw [abs_le]
    have h₁ := hd a z
    have h₂ := hd a v
    have h₃ := hd v z
    omega
  change ((d a z : ℚ) + d a v - d v z)/2 = (((d a z : ℤ) + d a v - d v z : ℤ):ℚ)/2
  norm_cast

theorem cell_count : Fintype.card b.Cells ≤ 3*h := by
  have hs := Fintype.card_subtype_compl (fun e : b.E => e ∈ b.short)
  change Fintype.card b.Outer = Fintype.card b.E - Fintype.card ↥b.short at hs
  have hshort : Fintype.card ↥b.short ≤ Fintype.card b.E := Fintype.card_subtype_le _
  have he : Fintype.card b.E ≤ h := by rw [Fintype.card_fin]; exact Nat.le_of_lt_succ b.2.1.isLt
  change Fintype.card (↥b.short ⊕ b.Outer × Fin 3) ≤ _
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

omit [DecidableEq X] in
theorem radial_table_cells : Fintype.card (b.Cells × b.Points (X := X)) ≤
    (3*h)*(Fintype.card X+4*h) := by
  rw [Fintype.card_prod]
  apply Nat.mul_le_mul b.cell_count
  change Fintype.card (X ⊕ b.Nodes) ≤ _
  rw [Fintype.card_sum]
  exact Nat.add_le_add_left b.sizes.1 _

#print axioms radialAt_halfInteger
#print axioms radial_table_cells
end KiwiLean.R412.Routing.Diagram.Search.Shape
