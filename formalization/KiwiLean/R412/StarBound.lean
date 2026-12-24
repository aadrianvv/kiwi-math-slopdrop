import KiwiLean.R412.StarRecords
import KiwiLean.R412.StarSources

/-!
# R412: the coordinate count in every enumerated chart

The count is quadratic in the finite numbers of edge and directed
link types. Bound each end star separately and each interior turn
by its own short block. The stated fourth-power allowance leaves
considerable slack.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.StarPlan
open Adaptive

variable {X B L E : Type*} [Fintype L] [DecidableEq L] [Fintype E]
  {A : Atlas X B L} (P : StarPlan A E)

def allowance (e l : ℕ) := 2*(e+l+1)+(l+1)*(e+1)

omit [Fintype L] [DecidableEq L] in
theorem short_length (c : B) (x y : X) : (P.shortWord c x y).length ≤ Fintype.card E := by
  simpa only [shortWord,List.length_map,length_toList] using card_le_univ (P.short c)

omit [DecidableEq L] in
theorem block_length (c : B) (U : Finset L) (x y : X) :
    (P.block c U x y).length ≤ Fintype.card E + Fintype.card L := by
  rw [block,List.length_append,List.length_map,length_toList]
  exact Nat.add_le_add (P.short_length ..) (card_le_univ U)

omit [Fintype L] [DecidableEq L] in
theorem middle_length (e : L) (p : List L) (f : L) :
    (P.middle e p f).length ≤ (p.length+1)*(Fintype.card E+1) := by
  induction p generalizing e with
  | nil =>
    rw [middle,List.length_nil,zero_add,one_mul]
    exact (P.short_length ..).trans (Nat.le_succ _)
  | cons a p ih =>
    rw [middle,List.length_append,List.length_append,List.length_cons,List.length_nil,
      List.length_cons,Nat.succ_mul]
    have he : (P.turn e a).length ≤ Fintype.card E := P.short_length ..
    have := ih a
    omega

theorem word_bound (x y : X) {p : Route L} (hp : p ∈ Route.candidates L) :
    (P.parts x y p).n ≤ allowance (Fintype.card E) (Fintype.card L) := by
  change (P.word x y p).length ≤ _
  unfold allowance
  have hs (e : L) (u v : X) :
      (P.side e u v).length ≤ Fintype.card E + Fintype.card L := P.block_length ..
  cases p with
  | stay =>
    exact (P.block_length (A.tag x) (StarData.outgoing A (A.tag x)) x y).trans (by omega)
  | single e =>
    simp only [word,hop,List.length_append,List.length_cons,List.length_nil]
    have := hs e x (A.gate e)
    have := hs (A.rev e) (A.head e) y
    omega
  | many e p f =>
    have hh := (Route.mem_candidates _).mp hp
    rw [Route.length] at hh
    have hm := (P.middle_length e p f).trans (Nat.mul_le_mul_right _
      (show p.length+1 ≤ Fintype.card L+1 by omega))
    simp only [word,start,stop,List.length_append,List.length_cons,List.length_nil]
    have := hs e x (A.gate e)
    have := hs (A.rev f) (A.head f) y
    omega

omit [Fintype L] [DecidableEq L] [Fintype E] in
theorem allowance_le {e l h : ℕ} (he : e ≤ h) (hl : l ≤ 4*h+8) :
    allowance e l ≤ 1000*(h+1)^4 := by
  unfold allowance
  have h₁ := Nat.mul_le_mul (Nat.succ_le_succ hl) (Nat.succ_le_succ he)
  have h₂ : (h+1)^2 ≤ (h+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  nlinarith

end KiwiLean.R412.StarPlan
