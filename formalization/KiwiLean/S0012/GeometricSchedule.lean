import KiwiLean.S0012.Offspring
import KiwiLean.S0012.Visibility
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Dyadic marker scale, integer fourth-root truncation, and a visibility
window with a superlinear logarithmic penalty. The degree barrier between
all relevant distinct ranks is exact, not an asymptotic assumption. -/
namespace KiwiLean.S0012
open Set Filter
open scoped Classical
noncomputable section

def markerDepth (n : ℕ) : ℕ := ⌊(((n:ℝ)+2)^2-((n:ℝ)+2)*(Nat.sqrt (n+2)+1:ℕ))*Real.log 2 / Real.log (5/2:ℝ)⌋₊

def geometricSchedule : Schedule where
  marker := markerDegree
  cap n := if n ≤ 1 then 2 else markerDegree (Nat.sqrt (Nat.sqrt n))
  far n := n^4
  depth := markerDepth

theorem markerDegree_strictMono : StrictMono markerDegree := by
  intro i j h
  apply Nat.pow_lt_pow_right (by decide : 1<(2:ℕ))
  exact Nat.pow_lt_pow_left (by omega : i+2<j+2) (by decide : 2≠0)

theorem degree_injective : Function.Injective degree := by
  intro i j h
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => have := markerDegree_ge j; change 2=markerDegree j at h; omega
  | succ i =>
    cases j with
    | zero => have := markerDegree_ge i; change markerDegree i=2 at h; omega
    | succ j => exact congrArg Nat.succ (markerDegree_strictMono.injective h)

theorem geometric_cap_lt (n : ℕ) : geometricSchedule.cap n < geometricSchedule.marker n := by
  change (if n≤1 then 2 else markerDegree (Nat.sqrt (Nat.sqrt n))) < markerDegree n
  split
  · exact lt_of_lt_of_le (by decide : 2<16) (markerDegree_ge n)
  · apply markerDegree_strictMono
    exact lt_of_le_of_lt (Nat.sqrt_le_self _) (Nat.sqrt_lt_self (by omega))

theorem geometric_barrier {n j : ℕ} (hj : j < geometricSchedule.far n) :
    geometricSchedule.cap j < geometricSchedule.marker n := by
  change (if j≤1 then 2 else markerDegree (Nat.sqrt (Nat.sqrt j))) < markerDegree n
  split
  · exact lt_of_lt_of_le (by decide : 2<16) (markerDegree_ge n)
  · apply markerDegree_strictMono
    rw [Nat.sqrt_lt',Nat.sqrt_lt']
    simpa [geometricSchedule,←pow_mul] using hj

#print axioms degree_injective
#print axioms geometric_barrier
end
end KiwiLean.S0012
