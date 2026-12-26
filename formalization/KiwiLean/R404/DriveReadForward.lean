import KiwiLean.R404.DriveReadMotion

/-! Summing an estimate with an unsigned forward price difference.
The shift stays constant across the whole averaging interval, so
the total endpoint cost is bounded by the shift length. -/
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

variable {f g : ℕ → ℝ} {K N M r : ℕ} {ε : ℝ}

theorem difference (bound : ∀ i, g i ∈ Icc 0 1) (N r : ℕ) :
    (∑ i ∈ Finset.range N, (g (i+r)-g i)) ≤ (r:ℝ) := by
  have eq := Finset.sum_range_add g r N
  rw [add_comm r N,Finset.sum_range_add] at eq
  have lo : 0 ≤ ∑ i ∈ Finset.range r, g i := Finset.sum_nonneg fun i _ => (bound i).1
  have hi : ∑ i ∈ Finset.range r, g (N+i) ≤ (r:ℝ) := by
    simpa using Finset.sum_le_sum (s:=Finset.range r) (fun i _ => (bound (N+i)).2)
  rw [Finset.sum_sub_distrib]
  simp only [add_comm _ r]
  linarith

theorem forward (ep : 0 ≤ ε) (bound : ∀ i, g i ∈ Icc 0 1) (top : ∀ i, f i ≤ 1)
    (pay : ∀ i : ℕ, M ≤ i → i < N → f i ≤ 4*(g (i+r)-g i)+ε) :
    Exact.total f N ≤ 4*r + N*ε + 5*M := by
  let d := fun i : ℕ => if i < M then (5:ℝ) else 0
  have h : (∑ i ∈ Finset.range N, d i) ≤ 5*M := by
    rw [show (∑ i ∈ Finset.range N, d i) =
        ∑ _ ∈ (Finset.range N).filter (· < M), (5:ℝ) by simp only [d,Finset.sum_filter]]
    have sub : (Finset.range N).filter (· < M) ⊆ Finset.range M :=
      fun _ m => Finset.mem_range.mpr (Finset.mem_filter.mp m).2
    simpa [mul_comm] using Finset.sum_le_sum_of_subset_of_nonneg
      (f:=fun _ => (5:ℝ)) sub (fun _ _ _ => by norm_num)
  have each (i) (m : i ∈ Finset.range N) : f i ≤ 4*(g (i+r)-g i)+ε+d i := by
    rcases lt_or_ge i M with q|q
    · simp only [d,q,ite_true]
      linarith [(bound i).2,(bound (i+r)).1,top i]
    simpa [d,not_lt.mpr q] using pay i q (Finset.mem_range.mp m)
  apply (Finset.sum_le_sum each).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  linarith [difference bound N r]

#print axioms forward

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
