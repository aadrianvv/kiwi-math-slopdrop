import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed binomial weights. Absolute convergence at the boundary
is proved by telescoping the coefficient recurrence, without using
asymptotics for the gamma function. -/
namespace KiwiLean.P4a
open Filter Finset Real
open scoped Topology
noncomputable section

def signed (p : ℝ) (n : ℕ) := (-1 : ℝ)^n * Ring.choose p n

@[simp] theorem signed_zero (p : ℝ) : signed p 0 = 1 := by simp [signed]
@[simp] theorem signed_one (p : ℝ) : signed p 1 = -p := by simp [signed]

theorem signed_rec (p : ℝ) (n : ℕ) :
    (n+1 : ℝ) * signed p (n+1) = ((n:ℝ)-p) * signed p n := by
  have he : (n+1 : ℝ) * Ring.choose p (n+1) = Ring.choose p n * (p-n) := by
    simpa [nsmul_eq_mul] using Ring.choose_smul_choose p (Nat.le_succ n)
  unfold signed
  rw [pow_succ]
  calc
    _ = -((-1:ℝ)^n) * (((n:ℝ)+1) * Ring.choose p (n+1)) := by ring
    _ = _ := by rw [he]; ring

theorem signed_shift (p : ℝ) (n : ℕ) :
    (n+1 : ℝ) * signed p (n+1) = -p * signed (p-1) n := by
  have he : (n+1 : ℝ) * Ring.choose p (n+1) = p * Ring.choose (p-1) n := by
    simpa [nsmul_eq_mul] using
      Ring.choose_smul_choose p (n := n+1) (k := 1) (Nat.succ_pos n)
  unfold signed
  rw [pow_succ]
  calc
    _ = -((-1:ℝ)^n) * (((n:ℝ)+1) * Ring.choose p (n+1)) := by ring
    _ = _ := by rw [he]; ring

variable {p x : ℝ}

theorem signed_summable (hp : 0 < p) (hp' : p < 2) : Summable (signed p) := by
  let b (k : ℕ) := ((k:ℝ)+2) * |signed p (k+2)|
  have hs (k : ℕ) : p * |signed p (k+2)| = b k - b (k+1) := by
    have hh := congrArg abs (signed_rec p (k+2))
    push_cast at hh
    have hk : 0 ≤ (k:ℝ)+2-p := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+2+1),
      abs_of_nonneg hk] at hh
    dsimp [b]
    push_cast
    rw [show k+1+2 = k+2+1 by omega]
    linarith only [hh]
  apply (summable_nat_add_iff 2).mp
  apply Summable.of_abs
  apply summable_of_sum_range_le (c := b 0 / p) (fun _ ↦ abs_nonneg _)
  intro n
  rw [le_div_iff₀' hp,mul_sum]
  simp_rw [hs]
  rw [sum_range_sub']
  exact sub_le_self _ (by unfold b; positivity)

theorem signed_power_lt (p : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    HasSum (fun n ↦ signed p n * x^n) ((1-x)^p) := by
  have hn : -x ∈ Metric.eball (0:ℝ) 1 := by
    rw [← ENNReal.ofReal_one,Metric.eball_ofReal]
    simpa [Metric.mem_ball,Real.norm_eq_abs,abs_of_nonneg hx] using hx'
  have hh := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := p)).hasSum hn
  simp only [zero_add,binomialSeries,
    FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] at hh
  rw [sub_eq_add_neg]
  convert hh using 1
  funext n
  rw [neg_pow]
  unfold signed
  ring

theorem signed_total (hp : 0 < p) (hp' : p < 2) : HasSum (signed p) 0 := by
  have hh := (signed_summable hp hp').hasSum
  have ha := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hh.tendsto_sum_nat
  have ht : Tendsto (fun x : ℝ ↦ (1-x)^p) (𝓝[<] 1) (𝓝 0) := by
    have h : Continuous (fun x : ℝ ↦ (1-x)^p) := by fun_prop
    simpa only [sub_self,zero_rpow hp.ne'] using
      (h.continuousWithinAt (x := (1:ℝ)) (s := Set.Iio 1)).tendsto
  have hu := tendsto_nhds_unique ha (ht.congr' (by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1))] with x hx hx'
    exact (signed_power_lt p (le_of_lt hx') hx).tsum_eq.symm))
  rwa [← hu]

theorem signed_power (hp : 0 < p) (hp' : p < 2) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    HasSum (fun n ↦ signed p n * x^n) ((1-x)^p) := by
  rcases hx'.eq_or_lt with rfl|h
  · simpa only [one_pow,mul_one,sub_self,zero_rpow hp.ne'] using signed_total hp hp'
  exact signed_power_lt _ hx h

#print axioms signed_shift
#print axioms signed_summable
#print axioms signed_power
end
end KiwiLean.P4a
