import KiwiLean.R404.DriveChannels

/-! Charge a round to a deterministic interval according to its start
time. Overshoot contributes at most one round to the whole interval. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

variable {U : Set Site} {ε K A M b : ℝ} (P : Plan U ε K A M b) (T : ℝ)

def window (s t : ℝ) (_ : ℕ) (y : P.pos) : ℝ :=
  if (P.view y).state.clock ∈ Ico s t then 1 else 0

theorem window_small (s t : ℝ) (k : ℕ) (y : P.pos) :
    |window P s t k y| ≤ 1 := by
  unfold window
  split <;> simp

theorem clock_ineq {s t x y δ : ℝ} (lo : x ≤ y) (hi : y-x ≤ δ) :
    (if x ∈ Ico s t then (1:ℝ) else 0)^2*(y-x) + max 0 (t+δ-max y s) ≤
      max 0 (t+δ-max x s) := by
  split
  · rename_i h
    rw [max_eq_left h.1,max_eq_left (h.1.trans lo),one_pow,one_mul,
      max_eq_right (by linarith [h.2] : 0 ≤ t+δ-y)]
    exact le_trans (by linarith : y-x+(t+δ-y) ≤ t+δ-x) (le_max_right _ _)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_add]
  exact max_le_max le_rfl (sub_le_sub_left (max_le_max lo le_rfl) _)

theorem spent_window (s t : ℝ) (k : ℕ) (y : P.pos) (ω : Config) :
    (stats P T (window P s t) k y ω).2 ≤
      max 0 (t+2*mesh ε^2-max (P.view y).state.clock s) := by
  induction k generalizing y with
  | zero => exact le_max_left _ _
  | succ k ih =>
    rw [stats]
    split
    · cases P.rule y with
      | halt => exact le_max_left _ _
      | go _ r =>
        have d := (r.kinetic ω).jump
        change (window P s t k y)^2 * step r ω +
          (stats P T (window P s t) k (r.dest ω) ω).2 ≤ _
        exact (add_le_add le_rfl (ih (r.dest ω))).trans
          (clock_ineq (s:=s) (t:=t) (sub_nonneg.mp d.elapsed) d.tick)
    exact le_max_left _ _

theorem window_bound {s t : ℝ} (order : s ≤ t) (ω : Config) :
    (sample P T (window P s t) ω).2 ≤ t-s+2*mesh ε^2 := by
  refine (spent_window P T s t U.ncard P.first ω).trans (max_le ?_ ?_)
  · linarith [sq_nonneg (mesh ε)]
  linarith [le_max_right (P.view P.first).state.clock s]

#print axioms window_bound

end
end KiwiLean.R404.Triangular.Drive
