import KiwiLean.R404.DriveWeakSignal

/-! One exceptional set per field suffices for all compact
horizons and tolerances along any subsequence. The stopped signals
on the remaining samples have an asymptotic uniform modulus. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical

def Osc (T h δ : ℝ) (f : ℝ → ℝ) :=
  ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, |x-y| ≤ δ → |f x-f y| ≤ h

def Calm (T : ℝ) (a : ℕ → ℝ → ℝ) :=
  (∀ n, a n 0 = 0) ∧ ∀ h : ℝ, 0 < h → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, Osc T h δ (a n)

theorem split_price {η : ℝ} (p : 0 ≤ η) (n : ℕ) :
    (∑ i : Fin n, η/2^(i.val+1)) ≤ η := by
  rw [Fin.sum_univ_eq_sum_range (fun i => η/2^(i+1)) n]
  have e (k : ℕ) : ∑ i ∈ Finset.range k, η/2^(i+1) = η - η/2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih,pow_succ];ring
  rw [e]
  exact sub_le_self _ (by positivity)

namespace ChartPlan
variable {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b) (ω : Config)

theorem stopped_zero : stopped P ω 0 = 0 := by
  have pos := (clock_zero P ω).symm.trans_le (clock_mono P ω (Nat.zero_le U.ncard))
  have e := real_lift P ω 0 (Nat.zero_le _)
  rw [start,clock_zero,Finset.sum_range_zero] at e
  rw [stopped,min_eq_left pos,e]

theorem stopped_osc {k : ℕ} {T h δ : ℝ} (large : T ≤ k)
    (quiet : ω ∉ bad P.toPlan k h δ) : Osc T h δ (stopped P ω) := by
  have pos := (clock_zero P ω).symm.trans_le (clock_mono P ω (Nat.zero_le U.ncard))
  have range (x) (hx : x ∈ Icc 0 T) : min x (clock P ω U.ncard) ∈ Icc (0:ℝ) k :=
    ⟨le_min hx.1 pos, (min_le_left _ _).trans (hx.2.trans large)⟩
  intro x hx y hy d
  apply le_of_not_ge
  intro high
  refine quiet ⟨_,range x hx,_,range y hy,?_,high⟩
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  exact max_le d (by rw [sub_self,abs_zero];exact (abs_nonneg _).trans d)

end ChartPlan
#print axioms ChartPlan.stopped_osc

end
end KiwiLean.R404.Triangular.Drive
