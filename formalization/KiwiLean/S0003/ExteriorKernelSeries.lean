import KiwiLean.S0003.ExteriorKernelIntegral

namespace KiwiLean.S0003
open MeasureTheory Set
open scoped ENNReal
noncomputable section

theorem exterior_term_factor (d k j : ℕ) (R C : ℝ) (hR : 0 < R) :
    (1/(R*(2:ℝ)^j)^(d+k))*(C*(R*(2:ℝ)^(j+1))^d) =
      (C*2^d/R^k)*(((1:ℝ)/2)^k)^j := by
  have hh : (((1:ℝ)/2)^k)^j = 1/((2:ℝ)^j)^k := by
    rw [←pow_mul,mul_comm k j,pow_mul,div_pow,one_pow,div_pow,one_pow]
  rw [hh]
  simp only [pow_succ,mul_pow,pow_add]
  field_simp [hR.ne']

theorem exterior_series_sum (d k : ℕ) (hk : 0 < k) (R C : ℝ)
    (hR : 0 < R) (hC : 0 ≤ C) :
    (∑' j : ℕ, ENNReal.ofReal ((1/(R*(2:ℝ)^j)^(d+k))*(C*(R*(2:ℝ)^(j+1))^d))) =
      ENNReal.ofReal (C*2^d/R^k/(1-((1:ℝ)/2)^k)) := by
  let q : ℝ := ((1:ℝ)/2)^k
  let A : ℝ := C*2^d/R^k
  have hq0 : 0 ≤ q := by dsimp [q];positivity
  have hq1 : q < 1 := by
    dsimp [q]
    exact pow_lt_one₀ (by norm_num) (by norm_num) hk.ne'
  have hA : 0 ≤ A := by dsimp [A];positivity
  simp_rw [exterior_term_factor d k _ R C hR]
  change (∑' j : ℕ, ENNReal.ofReal (A*q^j)) = ENNReal.ofReal (A/(1-q))
  have hs : Summable (fun j : ℕ => A*q^j) := (summable_geometric_of_lt_one hq0 hq1).mul_left A
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hA (pow_nonneg hq0 _)) hs,
    tsum_mul_left,tsum_geometric_of_lt_one hq0 hq1,div_eq_mul_inv]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem exteriorKernelIntegral_explicit (μ : Measure X) (x : X) (R C : ℝ)
    (hR : 0 < R) (hC : 0 ≤ C) (d k : ℕ) (hk : 0 < k)
    (growth : ∀ r : ℝ, 0 < r → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C*r^d)) :
    ∫⁻ z in {z | R ≤ dist z x}, ENNReal.ofReal (1/(dist z x)^(d+k)) ∂μ ≤
      ENNReal.ofReal (C*2^d/R^k/(1-((1:ℝ)/2)^k)) := by
  exact (exterior_singular_lintegral μ x R C hR d (d+k) growth).trans_eq
    (exterior_series_sum d k hk R C hR hC)

#print axioms exterior_term_factor
#print axioms exterior_series_sum
#print axioms exteriorKernelIntegral_explicit
end
end KiwiLean.S0003
