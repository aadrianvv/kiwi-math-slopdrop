import KiwiLean.R412.SearchRowSchema
import KiwiLean.R412.SearchDimensionSchema
import KiwiLean.R412.SiteCount

/-! # Source-size bounds on every accepted LP schema, including incorrect guesses
Reject-before-allocation is vital for an actual approximation algorithm. This
bound does not assume a hidden geometry, winner, valid source adjacency, or
successful output. A row passing the finite rational checks already has at
most 2|X'| sites per edge, allowing explicit polynomial matrix dimensions.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 850000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Perturbation Stretch.Cone.Run Spread
variable {X : Type} [Fintype X] [DecidableEq X] {h D : ℕ} {b : Shape h} {g : Adj X}
  {xs : List X} {c : b.Clues X} (w : b.PreparedRow g xs c D) (o : X)
abbrev B := Fintype.card (b.Points (X := X))

include o in
omit [DecidableEq X] in
theorem nonzero : 0 < B (b := b) (X := X) :=
  Fintype.card_pos_iff.mpr ⟨Sum.inl o⟩

theorem all_matrices :
    let _ : Nonempty (Fin ((B (b := b) (X := X))^2)) :=
      ⟨⟨0,Nat.pow_pos (nonzero (b := b) o)⟩⟩
    let A := w.scheme o
    let k := 4*h+1
    A.sheet.size ≤ Schema.cols k (Fintype.card X) ∧
      A.sheet.height A.sheet.size ≤ Schema.rows k (Fintype.card X) := by
  intro hi A k
  let n := Fintype.card X
  let m := Schema.augmented k n
  let z := B (b := b) (X := X)
  have hz : z ≤ m := by
    change Fintype.card (X ⊕ b.Nodes) ≤ Fintype.card X+(4*h+1)
    rw [Fintype.card_sum]
    have := b.sizes.1
    omega
  have he : Fintype.card b.Cells ≤ k := by have := b.cell_count; dsimp [k]; omega
  have hl : Fintype.card b.RawRays ≤ 2*k := by
    rw [Fintype.card_prod,Fintype.card_bool]
    have ha := Fintype.card_subtype_le (fun e : b.Cells => b.rawLong e=true)
    omega
  have hp : Fintype.card w.Pins ≤ 2*k*m := by
    change Fintype.card (Σ e, Fin (A.steps e + 1)) ≤ _
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _e : b.Cells,2*m := sum_le_sum fun e _ => by
        rw [Fintype.card_fin]
        exact (Scheme.steps_le A e).trans (Nat.mul_le_mul_left 2 hz)
      _ = Fintype.card b.Cells*(2*m) := by simp
      _ ≤ k*(2*m) := Nat.mul_le_mul_right _ he
      _ = _ := by ring
  have hq : Fintype.card (w.Pins × Fin (z^2) × b.Points (X := X)) ≤ Schema.labels k n := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
    change _ ≤ (2*k*m)*(m^2)*m
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul hp (Nat.mul_le_mul (Nat.pow_le_pow_left hz _) hz)
  have hs (e) : A.steps e ≤ 2*m :=
    (Nat.le_succ _).trans ((Scheme.steps_le A e).trans (Nat.mul_le_mul_left 2 hz))
  have hl2 : Nat.clog 2 (2*z) ≤ 2*m :=
    (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := 2*z)).le).trans (Nat.mul_le_mul_left _ hz)
  have hN : A.N ≤ Schema.generations k n := by
    have H := ScaleTable.count (directions h) (n := z) (nonzero (b := b) o)
    apply (Nat.le_succ _).trans (H.trans ?_)
    change 4096*((directions h+1)^2*Nat.clog 2 (2*z)) ≤ (4096*(directions k+1)^2)*(2*m)
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul _ hl2
    have hik : h ≤ k := by dsimp [k]; omega
    unfold directions
    gcongr
  exact Schema.matrix_le A.sheet hz hq he hl hs hN

#print axioms all_matrices
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
