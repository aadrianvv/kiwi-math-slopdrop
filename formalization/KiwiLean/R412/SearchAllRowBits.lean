import KiwiLean.R412.SearchRawWords
import KiwiLean.R412.SearchAllRowBudget
import KiwiLean.R412.ForestPrecision

/-! # Input precision on bad guessed rows, without a geometric certificate

The "local discipline" certificate of a good row is not available on
every guessed row. Instead use the literal local word arrays. Their
fixed-host length bound yields a bound on all rational LP entries
(coefficient and right-hand side), even for a wrong but accepted row.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 850000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Spread
variable {X : Type} [DecidableEq X] [Fintype X] {h D : ℕ} {b : Shape h} {g : Adj X}
  {xs : List X} {c : b.Clues X} (w : b.PreparedRow g xs c D) (o : X)
variable [Nonempty (Fin ((Fintype.card (b.Points (X := X)))^2))]

theorem local_terms_budget (x y : b.Points (X := X)) (l : Option b.RawRays) :
    ((w.scheme o).sheet.parts x y (localRoute l)).n+1 ≤ directions h+1 := by
  have he := b.cell_count
  have hr : Fintype.card b.RawRays ≤ 2*Fintype.card b.Cells := by
    change Fintype.card ({e : b.Cells // b.rawLong e=true} × Bool) ≤ _
    rw [Fintype.card_prod,Fintype.card_bool]
    have := Fintype.card_subtype_le (fun e : b.Cells => b.rawLong e=true)
    omega
  have hh := b.local_word_length w.tag x y l
  rw [b.localParts_exact w.tag w.ok.2.1 x y l] at hh
  change ((b.makePlan w.tag w.ok.2.1).parts x y (localRoute l)).n+1 ≤ _
  unfold directions
  nlinarith [Nat.zero_le (h^2),Nat.zero_le (h^3),Nat.zero_le (h^4)]

theorem all_coefficients {m : ℕ} (J : (w.scheme o).sheet.Columns ↪ Fin m) :
    ((w.scheme o).sheet.matrix J).bits (Tests.blockBits (w.scheme o).enc) := by
  let A := w.scheme o
  have hz : 0 < Fintype.card (b.Points (X := X)) :=
    Fintype.card_pos_iff.mpr ⟨Sum.inl o⟩
  obtain ⟨hc,hd,hk,hs,hb⟩ := A.precision hz
  have hd' : directions h+1 ≤ 2^A.enc := by
    change (↑(directions h):ℝ)+1 ≤ (2:ℝ)^A.enc at hb
    exact_mod_cast hb
  exact A.sheet.short J hc hd hk hs (fun x y l _ => (w.local_terms_budget o x y l).trans hd')

#print axioms all_coefficients
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
