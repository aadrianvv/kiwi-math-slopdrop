import KiwiLean.R033.SeriesTail
import KiwiLean.R033.ProfileConvolution
/-! Polynomial prefix losses cannot destroy almost-sure subexponential growth
of the coefficients. No first moment for the *conditioned* coordinate process,
uniform or otherwise, is assumed here. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal Topology

theorem ae_tempered_of_square_price {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    (Y:ℕ→Ω→ℝ) (k:ℕ) {D t:ℝ} (t0:0<t)(t1:t<1)
    (price:∀i:ℕ,(μ.real {w|1/t^i≤|Y i w|})^2 ≤ D*((i:ℝ)+1)^k*(t^i)^2):
    ∀ᵐ w ∂μ,∀ᶠ i:ℕ in atTop,|Y i w|≤1/t^i:=by
  let A:=fun i:ℕ=>{w|1/t^i≤|Y i w|}
  let K:=max 1 D
  have K1:1≤K:=le_max_left _ _
  have K0:0≤K:=zero_le_one.trans K1
  have DK:D≤K^2:=(le_max_right _ _).trans (by nlinarith only [K1,sq_nonneg (K-1)])
  have major(i:ℕ):μ.real (A i)≤K*(t^i*((i:ℝ)+1)^k):=by
    let n:=((i:ℝ)+1)^k
    have n1:1≤n:=one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) i])
    have n0:0≤n:=zero_le_one.trans n1
    have F:D*n≤K^2*n^2:=mul_le_mul DK (by nlinarith only [n1,sq_nonneg (n-1)]) n0 (sq_nonneg K)
    have E:(μ.real (A i))^2≤(K*(t^i*n))^2:=calc
      _ ≤ D*n*(t^i)^2:=price i
      _ ≤ K^2*n^2*(t^i)^2:=mul_le_mul_of_nonneg_right F (sq_nonneg _)
      _ = _ :=by ring
    exact le_of_sq_le_sq E (mul_nonneg K0 (mul_nonneg (pow_nonneg t0.le _) n0))
  have S:Summable (fun i:ℕ=>K*(t^i*((i:ℝ)+1)^k)):=by
    simpa only [Real.rpow_natCast] using (kernel_summable (Nat.cast_nonneg (α:=ℝ) k) t0 t1).mul_left K
  have rr:Summable (fun i:ℕ=>μ.real (A i)):=Summable.of_nonneg_of_le (fun _=>measureReal_nonneg) major S
  have fin:(∑'i:ℕ,μ (A i))≠∞:=by
    have eq:(∑'i:ℕ,ENNReal.ofReal (μ.real (A i)))=∑'i:ℕ,μ (A i):=tsum_congr (fun i=>ofReal_measureReal (measure_ne_top μ (A i)))
    rw [←eq];exact rr.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem fin] with w hw
  filter_upwards [hw] with i hi
  exact (lt_of_not_ge hi).le
#print axioms ae_tempered_of_square_price
end KiwiLean.R033
