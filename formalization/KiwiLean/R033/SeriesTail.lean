import KiwiLean.R033.IIDCovariance
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Normed
/-! Compact Kac-series tails are exponentially small even under an
arbitrary dependent coefficient law with uniformly bounded first moments.
No density, Gaussianity, or supremum measurability assumption. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal Topology
def kacSeries (v:ℕ→ℝ) (x:ℝ):ℝ:=∑'j:ℕ,v j*x^j

theorem ae_coefficient_envelope {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    (X:ℕ→Ω→ℝ) (int:∀i,Integrable (X i) μ) {C t:ℝ} (U:∀i,(∫w,|X i w| ∂μ)≤C)
    (t0:0<t) (t1:t<1):∀ᵐ w ∂μ,∀ᶠ i:ℕ in atTop,|X i w|≤1/t^i:=by
  let A:=fun i:ℕ=>{w|1/t^i ≤ |X i w|}
  have mk(i:ℕ):μ.real (A i)≤C*t^i:=by
    have H:=mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=fun w=>|X i w|)
      (ae_of_all _ (fun _=>abs_nonneg _)) (int i).abs (1/t^i)
    have pos:0<t^i:=pow_pos t0 _
    have G:=mul_le_mul_of_nonneg_left (H.trans (U i)) pos.le
    change t^i*(1/t^i*μ.real (A i))≤t^i*C at G
    rwa [←mul_assoc,mul_one_div_cancel pos.ne',one_mul,mul_comm (t^i) C] at G
  have fin:(∑'i:ℕ,μ (A i))≠∞:=by
    have S:Summable (fun i:ℕ=>μ.real (A i)):=Summable.of_nonneg_of_le (fun _=>measureReal_nonneg)
      mk ((summable_geometric_of_lt_one t0.le t1).mul_left C)
    have eq:(∑'i:ℕ,ENNReal.ofReal (μ.real (A i)))=∑'i:ℕ,μ (A i):=tsum_congr (fun i=>ofReal_measureReal (measure_ne_top μ (A i)))
    rw [←eq];exact S.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem fin] with w hw
  filter_upwards [hw] with i hi
  exact (lt_of_not_ge hi).le

theorem compact_power_series_tail (v:ℕ→ℝ) {r t s:ℝ} (r0:0≤r) (t0:0<t)
    (s0:0<s) (s1:s<1) (ratio:r/t<s)
    (envelope:∀ᶠ j:ℕ in atTop,|v j|≤1/t^j):
    ∀ᶠ n:ℕ in atTop,∀ x:ℝ,|x|≤r→|kacSeries v x-(kac n v).eval x|≤s^n:=by
  let q:=r/t
  have q0:0≤q:=div_nonneg r0 t0.le
  have q1:q<1:=ratio.trans s1
  have gp:=summable_geometric_of_lt_one q0 q1
  have gt:Tendsto (fun n:ℕ=>(q/s)^n) atTop (𝓝 0):=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg q0 s0.le) ((div_lt_one s0).mpr ratio)
  obtain ⟨K,hK⟩:=eventually_atTop.1 envelope
  filter_upwards [eventually_ge_atTop K,(tendsto_order.1 gt).2 (1-q) (sub_pos.mpr q1)] with n nK small
  intro x hx
  have tbd(j:ℕ):|v (j+n)*x^(j+n)|≤q^n*q^j:=by
    have B:=mul_le_mul (hK (j+n) (by omega)) (pow_le_pow_left₀ (abs_nonneg _) hx (j+n))
      (pow_nonneg (abs_nonneg _) _) (one_div_nonneg.mpr (pow_pos t0 _).le)
    rw [abs_mul,abs_pow]
    calc _ ≤ _ :=B
         _ = q^n*q^j:=by dsimp only [q];rw [←pow_add,Nat.add_comm n j,div_pow];ring
  have ab:Summable (fun j:ℕ=>|v (j+n)*x^(j+n)|):=Summable.of_nonneg_of_le (fun _=>abs_nonneg _)
    tbd (gp.mul_left (q^n))
  have norm:Summable (fun j:ℕ=>‖v (j+n)*x^(j+n)‖):=by simpa only [Real.norm_eq_abs] using ab
  have full:Summable (fun j:ℕ=>v j*x^j):=(summable_nat_add_iff n).1 norm.of_norm
  rw [kacSeries,kac_eval,←full.sum_add_tsum_nat_add n,add_sub_cancel_left]
  calc
    _ ≤ ∑'j:ℕ,|v (j+n)*x^(j+n)|:=by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm norm
    _ ≤ ∑'j:ℕ,q^n*q^j:=ab.tsum_le_tsum tbd (gp.mul_left _)
    _ = q^n/(1-q):=by rw [tsum_mul_left,tsum_geometric_of_lt_one q0 q1,div_eq_mul_inv]
    _ ≤ s^n:=by
      rw [div_pow] at small
      have z:=(div_lt_iff₀ (pow_pos s0 _)).mp small
      apply (div_le_iff₀ (sub_pos.mpr q1)).mpr
      linarith only [z]

theorem ae_compact_kac_tail {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    (X:ℕ→Ω→ℝ) (int:∀i,Integrable (X i) μ) {C r s:ℝ} (U:∀i,(∫w,|X i w| ∂μ)≤C)
    (r0:0≤r) (rs:r<s) (s1:s<1):
    ∀ᵐ w ∂μ,∀ᶠ n:ℕ in atTop,∀x:ℝ,|x|≤r→
      |kacSeries (fun i=>X i w) x-(kac n (fun i=>X i w)).eval x|≤s^n:=by
  have s0:=r0.trans_lt rs
  obtain ⟨t,rt,t1⟩:=exists_between ((div_lt_one s0).mpr rs)
  have t0:0<t:=(div_nonneg r0 s0.le).trans_lt rt
  have bound:r/t<s:=by apply (div_lt_iff₀ t0).mpr;have Z:=(div_lt_iff₀ s0).mp rt;linarith
  filter_upwards [ae_coefficient_envelope X int U t0 t1] with w hw
  exact compact_power_series_tail _ r0 t0 s0 s1 bound hw
#print axioms ae_compact_kac_tail
end KiwiLean.R033
