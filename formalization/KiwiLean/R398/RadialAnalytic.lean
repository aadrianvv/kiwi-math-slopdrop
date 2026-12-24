import KiwiLean.R398.RadialEuler
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Termwise differentiation in the disk

We keep coefficients explicit so the differential equation follows
directly from their recurrence. Uniform convergence on the closed unit
disk is separate from differentiation on its interior.
-/

namespace KiwiLean.R398.Arm.Transform.Radial

open KiwiLean.R404.Triangular Complex Set Filter Metric
open scoped Real Topology
noncomputable section

def Good (a : ℕ → ℂ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖a n‖ * r^n)

def diff (a : ℕ → ℂ) (n : ℕ) : ℂ := ((n+1:ℕ):ℂ) * a (n+1)

def powerSum (a : ℕ → ℂ) (z : ℂ) := ∑' n, a n * z^n

theorem coeff_good (s : ℂ) (j : ℕ) : Good (coeff s j) := by
  intro r rp small
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun n => mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ rp small.le))
    (coeff_summable s j)

theorem powerSum_continuous (s : ℂ) (j : ℕ) :
    ContinuousOn (powerSum (coeff s j)) (closedBall 0 1) := by
  refine continuousOn_tsum (fun n => by fun_prop) (coeff_summable s j) ?_
  intro n z hz
  rw [mem_closedBall,dist_zero_right] at hz
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)

variable {a : ℕ → ℂ} {z : ℂ}

theorem Good.series (ga : Good a) (hz : ‖z‖ < 1) :
    Summable (fun n => a n * z^n) :=
  Summable.of_norm_bounded (ga _ (norm_nonneg _) hz)
    (fun n => by rw [norm_mul,norm_pow])

theorem Good.next (ga : Good a) : Good (diff a) := by
  intro r rp small
  obtain ⟨ρ,rr,lt⟩ := exists_between small
  have pos := rp.trans_lt rr
  have i := ga ρ pos.le lt
  let L := ∑' n, ‖a n‖ * ρ^n
  have small' : r/ρ < 1 := (div_lt_one pos).mpr rr
  have q : ‖r/ρ‖ < 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)];exact small'
  have series : Summable (fun n : ℕ => ((n:ℝ)+1) * (r/ρ)^n) := by
    simpa only [add_mul,one_mul,pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 q).add (summable_geometric_of_norm_lt_one q)
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ (series.mul_left (L/ρ))
  intro n
  have term : ‖a (n+1)‖ * ρ^(n+1) ≤ L := i.le_tsum (n+1) (fun _ _ => by positivity)
  rw [diff,norm_mul,Complex.norm_natCast,Nat.cast_succ,div_pow]
  have e := mul_le_mul_of_nonneg_right term (by positivity : 0 ≤ r^n)
  rw [pow_succ] at e
  field_simp
  linarith only [e]

theorem Good.derivative (ga : Good a) (hz : ‖z‖ < 1) :
    HasDerivAt (powerSum a) (powerSum (diff a) z) z := by
  obtain ⟨r,zr,small⟩ := exists_between hz
  have rp := (norm_nonneg _).trans_lt zr
  let d : ℕ → ℂ → ℂ := fun n x => a n * (n * x^(n-1))
  let u : ℕ → ℝ := fun n => ‖a n‖ * (n * r^(n-1))
  have di : Summable u := by
    apply (summable_nat_add_iff 1).mp
    have eq (n : ℕ) : u (n+1) = ‖diff a n‖*r^n := by
      simp only [u,diff,norm_mul,Complex.norm_natCast,Nat.add_sub_cancel]
      ring
    simp_rw [eq]
    exact ga.next _ rp.le small
  have step (n : ℕ) (x : ℂ) (hx : x ∈ ball (0:ℂ) r) : ‖d n x‖ ≤ u n := by
    rw [mem_ball,dist_zero_right] at hx
    simp only [d,u,norm_mul,Complex.norm_natCast,norm_pow]
    gcongr
  have inside : z ∈ ball (0:ℂ) r := by rwa [mem_ball,dist_zero_right]
  have derivative := hasDerivAt_tsum_of_isPreconnected
    (g := fun n x => a n * x^n) (g' := d) di isOpen_ball (convex_ball (0:ℂ) r).isPreconnected
    (fun n x _ => (hasDerivAt_pow n x).const_mul _) step inside (ga.series hz) inside
  apply derivative.congr_deriv
  rw [(Summable.of_norm_bounded di (fun n => step n z inside)).tsum_eq_zero_add]
  simp only [d,Nat.cast_zero,zero_mul,mul_zero,zero_add,Nat.add_sub_cancel,powerSum,diff]
  congr 1
  funext n
  ring

end
end KiwiLean.R398.Arm.Transform.Radial
