import KiwiLean.R404.RingRoughMeanOrder

/-! Tauberian step with no boundedness hypothesis. A block length
of order n divided by the modulus of slow decrease suffices. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact
variable {f : ℕ → ℝ} {v : ℝ}

theorem Slow.limit (h : Slow f) (avg : Mean f v) : Tendsto f atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨K,order⟩ := h _ (half_pos ep)
  let M := K+2
  have large : 2 ≤ M := by unfold M;omega
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  let δ := ε/(16*M)
  have dp : 0 < δ := by unfold δ;positivity
  have eq : δ*(16*M) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨N,ok⟩ := eventually_atTop.mp (avg.error dp)
  filter_upwards [eventually_ge_atTop (2*N+2*M)] with n big
  let r := n/M
  have low : r*M ≤ n := Nat.div_mul_le_self n M
  have high : n < (r+1)*M := (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mp (Nat.lt_succ_self _)
  have half : 2*r ≤ n := (Nat.mul_le_mul_right _ large).trans (by rwa [Nat.mul_comm M r])
  have rp : 1 ≤ r := (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr (by omega)
  have sh : r*K+r ≤ n := by unfold M at low; rw [Nat.mul_add] at low;omega
  obtain ⟨a,b⟩ := block_bounds order (n:=n) (r:=r) (by unfold M at big;omega) sh
  have high' : (n:ℝ) ≤ 2*r*M := by
    exact_mod_cast high.le.trans (Nat.mul_le_mul_right M (show r+1 ≤ 2*r by omega))
  have delta : δ*n ≤ ε/8*r := by
    calc
      _ ≤ δ*(2*r*M) := mul_le_mul_of_nonneg_left high' dp.le
      _ = ε/8*r := by rw [← eq];ring
  obtain ⟨p,q⟩ := ok n (by omega)
  have plus := (ok (n+r) (by omega)).2
  have minus := (ok (n-r) (by omega)).2
  rw [Nat.cast_add] at plus
  rw [Nat.cast_sub (by omega : r ≤ n)] at minus
  have positive : 0 < (r:ℝ) := by exact_mod_cast rp
  have tiny := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr
    (show r ≤ n by omega)) dp.le
  rw [Real.dist_eq,abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ positive.le
    linarith only [minus,p,b,delta,mul_pos dp positive,mul_pos ep positive]
  apply lt_of_mul_lt_mul_left _ positive.le
  linarith only [plus,p,a,delta,tiny,mul_pos ep positive]

#print axioms Slow.limit
end Exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
