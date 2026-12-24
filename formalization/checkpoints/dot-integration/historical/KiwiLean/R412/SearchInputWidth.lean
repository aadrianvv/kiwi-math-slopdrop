import KiwiLean.R412.SearchAllRowBits

/-! The LP coefficient budget in source-size units for all guesses.
The hidden D is not a free precision parameter: the actual scan uses
D ≤ 4n. The level is bounded by the fixed topology budget, and each
graph contributes only n+O_h(1) vertices to the graph used by the LP.
This estimates arithmetic *input* size, not yet whole-program bit-time. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 850000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Schema
open Adaptive Spread

def encodingCeiling (h n : ℕ) :=
  let m := n+4*h+1
  let d := distanceUnit h h 1*(4*n)
  let W := (4*55296+4)*(2*m)^3
  let B := directions h
  let K := 10^14*(B+1)^8*(extent h)^2*W*d
  let scale := (100000000*(4096*((B+1)^2*(2*m))))^12
  Tests.blockBits (K+(B+1)+scale*m^2+m^2+(3*h*(2*m))*(m^2*m))

theorem encoding_polynomial (h : ℕ) : Growth id (encodingCeiling h) := by
  let m := ((Growth.self (id : ℕ → ℕ)).add (Growth.const (4*h))).succ
  let d := (Growth.const (distanceUnit h h 1)).mul ((Growth.const 4).mul (Growth.self (id : ℕ → ℕ)))
  let W := (Growth.const (4*55296+4)).mul (((Growth.const 2).mul m).pow 3)
  let B := directions h
  let K := ((Growth.const (10^14*(B+1)^8*(extent h)^2)).mul W).mul d
  let scale := ((Growth.const 100000000).mul ((Growth.const 4096).mul
    ((Growth.const ((B+1)^2)).mul ((Growth.const 2).mul m)))).pow 12
  let labels := ((Growth.const (3*h)).mul ((Growth.const 2).mul m)).mul ((m.pow 2).mul m)
  let rhs := (((K.add (Growth.const (B+1))).add (scale.mul (m.pow 2))).add (m.pow 2)).add labels
  exact (Growth.const 65).add ((Growth.const 30).mul rhs)

end KiwiLean.R412.Routing.Diagram.Search.Schema

namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Spread
variable {X : Type} [Fintype X] [DecidableEq X] {h D : ℕ} {b : Shape h}
  {g : Stretch.Cone.Run.Adj X} {xs : List X} {c : b.Clues X}
  (w : b.PreparedRow g xs c D) (o : X)
variable [Nonempty (Fin ((Fintype.card (b.Points (X := X)))^2))]

omit [Nonempty (Fin (Fintype.card (b.Points (X := X)) ^ 2))] in
theorem width_in_source (hd : D ≤ 4*Fintype.card X) :
    Tests.blockBits (w.scheme o).enc ≤ Schema.encodingCeiling h (Fintype.card X) := by
  let M := Fintype.card X+4*h+1
  let z := Fintype.card (b.Points (X := X))
  let B := directions h
  let A := w.scheme o
  have hz : z ≤ M := by
    change Fintype.card (X ⊕ b.Nodes) ≤ Fintype.card X+4*h+1
    rw [Fintype.card_sum]; have := b.sizes.1; omega
  have hh : Nat.clog 2 (2*z) ≤ 2*M :=
    (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := 2*z)).le).trans (Nat.mul_le_mul_left 2 hz)
  have he := b.cell_count
  have hs : Fintype.card w.Pins ≤ 3*h*(2*M) := by
    change Fintype.card (Σ e, Fin (A.steps e + 1)) ≤ _
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _e : b.Cells,2*M := sum_le_sum fun e _ => by
        rw [Fintype.card_fin]; exact (A.steps_le e).trans (Nat.mul_le_mul_left 2 hz)
      _ = Fintype.card b.Cells*(2*M) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ he
  have hD : distanceUnit h b.level.val D ≤ distanceUnit h h 1*(4*Fintype.card X) :=
    (unit_upper (Nat.le_of_lt_succ b.level.isLt) D).trans (Nat.mul_le_mul_left _ hd)
  have hW : Stretch.allowance 55296 3 z ≤ (4*55296+4)*(2*M)^3 := by
    unfold Stretch.allowance Perturbation.levels
    gcongr
  have hB : ScaleTable.base z B ≤ (100000000*(4096*((B+1)^2*(2*M))))^12 := by
    unfold ScaleTable.base ScaleTable.width ScaleTable.depth
    gcongr
  have hI : Fintype.card (Fin (z^2)) ≤ M^2 := by rw [Fintype.card_fin]; gcongr
  have hL : Fintype.card (w.Pins × Fin (z^2) × b.Points (X := X)) ≤ (3*h*(2*M))*(M^2*M) := by
    rw [Fintype.card_prod,Fintype.card_prod]
    exact Nat.mul_le_mul hs (Nat.mul_le_mul hI hz)
  unfold Schema.encodingCeiling Tests.blockBits
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  unfold Scheme.enc
  apply (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := _)).le).trans
  change 10^14*(B+1)^8*(extent h)^2*Stretch.allowance 55296 3 z*distanceUnit h b.level.val D+
    (B+1)+ScaleTable.base z B*z^2+Fintype.card (Fin (z^2))+
    Fintype.card (w.Pins × Fin (z^2) × b.Points (X := X)) ≤ _
  gcongr

#print axioms width_in_source
#print axioms Schema.encoding_polynomial
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
