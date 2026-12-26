import KiwiLean.S0009.PairLaw
import KiwiLean.S0009.DriftPeak

/-! Pairwise exceedance estimates for both sampling schemes.
For killed trajectories the bound is sharp near the diagonal, and
has an additional exponential saving at large spatial separation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt
variable (V : Tilt)

def joint (a z : ℤ) (x y : ℝ) : Set Word :=
  {w | x ≤ V.height w a ∧ y ≤ V.height w z}

lemma killed_ticks {a z : ℤ} (e : z ≠ a) (n : ℕ) :
    V.killed.law.real (Tick {a,z} (n+1)) ≤ V.retain (z-a)^n := by
  rw [Nat.add_comm n,tick_chain]
  have C := pow_nonneg (V.retain_nn (z-a)) n
  apply (Coin.chain_real (tick_stop _ _) C (fun _ _ => tick_stop _ _) ?_).trans
  · exact mul_le_of_le_one_left C (V.killed.stop_real (tick_stop _ _))
  intro w q
  rcases shifted_pair q with h|h
  · rw [h];exact V.pair_returns (sub_ne_zero.mpr e) n
  rw [h,←V.retain_neg]
  exact V.pair_returns (neg_ne_zero.mpr (sub_ne_zero.mpr e)) n

lemma drift_ticks {a z : ℤ} (e : z ≠ a) (n : ℕ) :
    V.drift.law.real (Tick {a,z} (n+1)) ≤ V.retain (z-a)^n / V.corr (z-a) := by
  rw [Nat.add_comm n,tick_chain]
  have C := div_nonneg (pow_nonneg (V.retain_nn (z-a)) n) (V.corr_pos (z-a)).le
  apply (Coin.chain_real (tick_stop _ _) C (fun _ _ => tick_stop _ _) ?_).trans
  · exact mul_le_of_le_one_left C (V.drift.stop_real (tick_stop _ _))
  intro w q
  rcases shifted_pair q with h|h
  · rw [h];exact V.drift_pair_returns (sub_ne_zero.mpr e) n
  rw [h,←V.retain_neg,←V.corr_neg]
  exact V.drift_pair_returns (neg_ne_zero.mpr (sub_ne_zero.mpr e)) n

lemma joint_stop {a z : ℤ} (e : z ≠ a) {x y : ℝ} (p : 0 < x+y) :
    ∃ n : ℕ, V.joint a z x y ⊆ join (Tick {a,z} (n+1)) univ ∧
      V.retain (z-a)^n ≤ exp ((1-(x+y))/(1+V.corr (z-a))) := by
  have sp := V.speed_pos
  obtain ⟨n,d⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ceil_pos.mpr (div_pos p sp)).ne'
  refine ⟨n,?_,?_⟩
  · rintro w ⟨hx,hy⟩
    have H : n+1 ≤ arrivals w {a,z} := by
      rw [←Nat.succ_eq_add_one,←d,Nat.ceil_le,div_le_iff₀ sp,arrivals_pair w e.symm,Nat.cast_add]
      unfold height at hx hy
      linarith
    obtain ⟨u,hu,v,rfl⟩ := tick_split H
    exact ⟨u,hu,v,mem_univ _,rfl⟩
  have U : (x+y)/V.speed ≤ (n:ℝ)+1 := by simpa only [d,Nat.cast_succ] using Nat.le_ceil ((x+y)/V.speed)
  have D : V.retain (z-a) ≤ exp (-V.speed/(1+V.corr (z-a))) := by
    unfold retain
    rw [neg_div]
    linarith [add_one_le_exp (-(V.speed/(1+V.corr (z-a))))]
  apply (pow_le_pow_left₀ (V.retain_nn _) D n).trans
  rw [←Real.exp_nat_mul,←mul_div_assoc]
  have C := V.corr_pos (z-a)
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right
    (by linarith [(div_le_iff₀ sp).mp U,V.speed_lt]) (by positivity))

theorem killed_joint {a z : ℤ} (e : z ≠ a) {x y : ℝ} (p : 0 < x+y) :
    V.experiment.real (V.joint a z x y) ≤ exp ((1-(x+y))/(1+V.corr (z-a))) := by
  obtain ⟨n,q,d⟩ := V.joint_stop e p
  apply (measureReal_mono q).trans
  rw [measureReal_def,V.before_kill (tick_stop _ _)]
  exact (V.killed_ticks e n).trans d

theorem drift_joint (k : ℕ) {a z : ℤ} (e : z ≠ a) {x y : ℝ} (p : 0 < x+y) :
    (V.through k).real (V.joint a z x y) ≤ exp ((1-(x+y))/(1+V.corr (z-a))) / V.corr (z-a) := by
  obtain ⟨n,q,d⟩ := V.joint_stop e p
  rw [through,measureReal_def,Measure.restrict_apply (word_meas _)]
  apply le_trans _ ((V.drift_ticks e n).trans (div_le_div_of_nonneg_right d (V.corr_pos _).le))
  apply ENNReal.toReal_mono (V.drift.finite (tick_stop _ _))
  refine V.drift.stop_prefix (tick_stop _ _) ((pass_stop _).subset inter_subset_right) ?_
  intro w hw
  obtain ⟨u,hu,v,_,f⟩ := q hw.1
  exact ⟨u,hu,v,f⟩

end Tilt
end KiwiLean.S0009
