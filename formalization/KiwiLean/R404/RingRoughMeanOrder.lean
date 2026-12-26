import KiwiLean.R404.RingRoughExactResult

/-! One-sided local control is enough to recover ordinary convergence
from arithmetic means. Short forward and backward blocks control the
two deviations separately. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact
def Slow (f : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n : ℕ, K ≤ n → ∀ t : ℕ, t*K ≤ n → f n ≤ f (n+t)+ε

def total (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, f i
def Mean (f : ℕ → ℝ) (v : ℝ) := Tendsto (fun n => total f n / n) atTop (𝓝 v)

variable {f : ℕ → ℝ} {v ε : ℝ}

theorem Mean.error (h : Mean f v) (ep : 0 < ε) :
    ∀ᶠ n in atTop, (v-ε)*n ≤ total f n ∧ total f n ≤ (v+ε)*n := by
  filter_upwards [Metric.tendsto_nhds.mp h ε ep,eventually_gt_atTop (0:ℕ)] with n ok pos
  rw [Real.dist_eq,abs_lt] at ok
  have np : 0 < (n:ℝ) := by exact_mod_cast pos
  exact ⟨(le_div_iff₀ np).mp (by linarith),(div_le_iff₀ np).mp (by linarith)⟩

theorem block_bounds {K n r : ℕ}
    (order : ∀ i : ℕ, K ≤ i → ∀ t : ℕ, t*K ≤ i → f i ≤ f (i+t)+ε)
    (large : K+r ≤ n) (short : r*K+r ≤ n) :
    (r:ℝ)*(f n-ε) ≤ total f (n+r)-total f n ∧
    total f n-total f (n-r) ≤ (r:ℝ)*(f n+ε) := by
  have sub (a : ℕ) : total f (a+r)-total f a = ∑ i ∈ Finset.range r, f (a+i) := by
    simp [total,Finset.sum_range_add]
  rw [sub]
  have low := sub (n-r)
  rw [Nat.sub_add_cancel (by omega : r ≤ n)] at low
  rw [low]
  have unit (x : ℝ) : ∑ _i ∈ Finset.range r, x = (r:ℝ)*x := by simp
  rw [← unit,← unit]
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    have le := (Finset.mem_range.mp hi).le
    exact sub_le_iff_le_add.mpr (order n (by omega) i
      ((Nat.mul_le_mul_right K le).trans (by omega)))
  apply Finset.sum_le_sum
  intro i hi
  have lt := Finset.mem_range.mp hi
  have h := order (n-r+i) (by omega) (r-i)
    ((Nat.mul_le_mul_right K (Nat.sub_le r i)).trans (by omega))
  rwa [show n-r+i+(r-i) = n by omega] at h

#print axioms block_bounds
end Exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
