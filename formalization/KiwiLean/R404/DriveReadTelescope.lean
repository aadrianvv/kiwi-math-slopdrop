import KiwiLean.R404.DriveReadForward

/-! Arithmetic means of refill costs tend to zero whenever they
are controlled by short forward differences of a bounded price.
No marginal convergence is needed. -/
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

theorem telescope (bound : ∀ i, g i ∈ Icc 0 1) (rangeF : ∀ i, f i ∈ Icc 0 1)
    (pay : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ C : ℕ, 0 < C → ∀ᶠ i : ℕ in atTop,
      ∀ r : ℕ, r*K ≤ i → i ≤ r*C → f i ≤ 4*(g (i+r)-g i)+ε) :
    Mean f 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have p := half_pos ep
  obtain ⟨K,win⟩ := pay _ p
  let L : ℝ := 4 + 5*((K:ℝ)+1)
  have lp : 0 < L := by unfold L;positivity
  obtain ⟨C,c⟩ := exists_nat_gt (2*L / (ε/2))
  have cp : 0 < C := by exact_mod_cast (show 0 < (C:ℝ) from lt_trans (by positivity) c)
  obtain ⟨J,cost⟩ := eventually_atTop.mp (win C cp)
  filter_upwards [eventually_ge_atTop (J*C+C)] with N h
  have np : 0 < N := by omega
  have pos : 0 < (N:ℝ) := by exact_mod_cast np
  let r := N/C+1
  have large : J ≤ r := Nat.le_succ_of_le ((Nat.le_div_iff_mul_le cp).mpr (by omega))
  have upper : N ≤ r*C := by
    unfold r
    rw [add_one_mul]
    have := Nat.mod_add_div N C
    have := Nat.mod_lt N cp
    rw [mul_comm (N/C)]
    omega
  have lower : r*C ≤ 2*N := by
    unfold r
    rw [add_one_mul]
    have := Nat.div_mul_le_self N C
    omega
  have fac : (r:ℝ)*L < N*(ε/2) := by
    have q : (r:ℝ)*C ≤ 2*N := by exact_mod_cast lower
    have u := mul_lt_mul_of_pos_left ((div_lt_iff₀ p).mp c) pos
    have v := mul_le_mul_of_nonneg_right q lp.le
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ C by positivity)
    nlinarith only [u,v]
  have low : 0 ≤ Exact.total f N := Finset.sum_nonneg fun i _ => (rangeF i).1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg low pos.le),div_lt_iff₀ pos]
  have z := forward (M:=r*(K+1)) (r:=r) (N:=N) p.le bound (fun i => (rangeF i).2)
    (fun i hi lt => cost i (by rw [mul_add,mul_one] at hi;omega)
      r (by rw [mul_add,mul_one] at hi;omega) (lt.le.trans upper))
  push_cast at z
  unfold L at fac
  linarith only [z,fac]

#print axioms telescope

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
