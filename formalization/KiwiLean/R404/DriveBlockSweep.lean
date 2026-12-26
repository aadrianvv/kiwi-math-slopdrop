import KiwiLean.R404.DriveBlockAll
import KiwiLean.R404.DriveBlockCover
import KiwiLean.R404.DriveReadEdge

/-! Find a cheap translation of an arbitrary portion of an array.
The number of shifts is inversely proportional to the block radius,
offsetting the summed influence bound. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Disclosure

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {A : Set Config} {W : Site → Set Config}

open KiwiLean.R404.GPSRoom

variable {B : Set Config} {U : Set Site} {F : Finset Site}

namespace Circuit
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
variable {r t : ℕ} {S V : Set Site}


theorem inexpensive (T : Query) {ε : ℝ} (p : 0 < ε) {C : ℕ} (cp : 0 < C) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ t : ℕ, 80 ≤ t → ∀ n : ℕ, K*t ≤ n →
      ∀ r : ℕ, n ≤ r*C → ∀ F, Aligned F t → ∀ U, U ⊆ patches F t →
        ∃ j ≤ r, loss (T.vote n) (drag (diagonal j) U) ≤ ε := by
  have pos : 0 < (C:ℝ) := by exact_mod_cast cp
  obtain ⟨K,k,cost⟩ := all_blocks T (ε:=ε/(6*C)) (by positivity)
  refine ⟨K,k,?_⟩
  intro t ht n big r hi F h U s
  let l := r/(3*t)+1
  have lp : 0 < l := Nat.succ_pos _
  have tp : 0 < t := by omega
  have step : r ≤ l*(3*t) := by
    unfold l
    rw [add_one_mul,mul_comm (r/(3*t))]
    have := Nat.mod_add_div r (3*t)
    have := Nat.mod_lt r (show 0 < 3*t by omega)
    omega
  have a : n ≤ l*(3*C)*t := hi.trans ((Nat.mul_le_mul_right C step).trans_eq (by ring))
  have b := cost t ht n big _ a _ (packed_shifts h tp l)
  have pay := (combined (vote_search T n).answer s h tp l).trans
    (mul_le_mul_of_nonneg_left b (by norm_num))
  have eq : 2*(ε/(6*C) * ((l*(3*C):ℕ):ℝ)) = l*ε := by
    push_cast
    field_simp
    ring
  rw [eq] at pay
  by_contra! no
  have each (i) (m : i ∈ Finset.range l) : ε < loss (T.vote n) (drag (shift t i) U) := by
    have low : i ≤ r/(3*t) := Nat.le_of_lt_succ (Finset.mem_range.mp m)
    exact no _ ((Nat.mul_le_mul_right _ low).trans (Nat.div_mul_le_self r _))
  have small := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr lp.ne') each
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at small
  exact small.not_ge pay

#print axioms inexpensive

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
