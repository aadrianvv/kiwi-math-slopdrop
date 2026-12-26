import KiwiLean.S0009.Mark
import KiwiLean.S0009.TwinPrice

/-! Exact Laplace transform for the number of visits to a neighbour
during one successful return excursion. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter MeasureTheory
open scoped Topology
open scoped ENNReal

lemma Coin.mark_tick (P : Coin) {a b : ℤ} (e : a ≠ b) (z : ℤ) {s : ℝ} (su : s ≤ 1) :
    (P.mark z s).real (Tick {a} 1) = (P.mark z s).real (Twin a b) +
      (P.mark z s).real (Twin b a) * (P.mark (z-b) s).real (pass (a-b)) := by
  rw [tick_cut e,measureReal_union tick_disjoint (word_meas _)
    (P.mark_finite _ su (twin_stop _ _))
    (P.mark_finite _ su ((twin_stop _ _).join (pass_stop _))),
    P.mark_join (twin_stop _ _) (fun _ hw => (twin_mem.mp hw).2.1)]

lemma Coin.mark_returns (P : Coin) (z : ℤ) (s : ℝ) (n : ℕ) :
    (P.mark z s).real (Tick {0} n) = ((P.mark z s).real (Tick {0} 1))^n := by
  induction n with
  | zero =>
    rw [tick_zero,pow_zero,measureReal_def,mark,Measure.sum_smul_dirac_singleton]
    simp [localCount]
  | succ n ih =>
    rw [Nat.add_comm n,show 1+n = (0+1)+n by omega,tick_join,P.mark_join (tick_stop _ _)
      (a := 0) (fun _ hw => (tick_pos hw).2),sub_zero,ih,pow_add,pow_one]

namespace Tilt
variable (V : Tilt) {z : ℤ} (e : z ≠ 0) {s : ℝ} (sn : 0 ≤ s) (su : s ≤ 1)
include e sn su

lemma escape_denom : 0 < 1-(1-V.escape z)*s := by
  have E := V.escape_pos e
  rcases sn.eq_or_lt with rfl|st
  · norm_num
  nlinarith [mul_pos E st]

lemma marked_pass :
    (V.killed.mark 0 s).real (pass z) =
      V.escape z*V.corr z/(1-(1-V.escape z)*s) := by
  have H := V.killed.mark_tick e 0 su
  rw [←pass_tick e,sub_zero,sub_zero,V.killed.mark_fixed (n := 0)
    (fun _ hw => (twin_mem.mp hw).2.2) sn,V.killed.mark_fixed (n := 1)
    (fun _ hw => (twin_mem.mp hw).1) sn,pow_zero,pow_one,mul_one,
    V.twin_switch e,V.twin_stay e] at H
  rw [eq_div_iff (V.escape_denom e sn su).ne']
  linarith

lemma marked_return :
    (V.killed.mark z s).real (Tick {0} 1) = 1-V.speed -
      V.escape z*(V.corr z)^2*(1-s)/(1-(1-V.escape z)*s) := by
  have H := V.killed.mark_tick e.symm z su
  rw [zero_sub,sub_self,V.killed.mark_fixed (n := 0)
    (fun _ hw => (twin_mem.mp hw).2.2) sn,V.killed.mark_fixed (n := 1)
    (fun _ hw => (twin_mem.mp hw).1) sn,pow_zero,pow_one,mul_one,
    V.twin_stay e,V.twin_switch e,V.marked_pass (neg_ne_zero.mpr e) sn su,
    V.escape_neg,V.corr_neg] at H
  have B : V.speed = V.escape z * (1-(V.corr z)^2) :=
    (div_mul_cancel₀ V.speed (sub_pos.mpr (V.corr_sq_lt e)).ne').symm
  rw [H,B]
  have D := V.escape_denom e sn su
  field_simp
  ring

end Tilt
end KiwiLean.S0009
