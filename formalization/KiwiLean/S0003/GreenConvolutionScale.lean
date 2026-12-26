import KiwiLean.S0003.GreenConvolution

/-! Read the explicit whole-space convolution inequality at its exact
Newtonian separation scale R^{4-d} for d>4. -/
namespace KiwiLean.S0003
open MeasureTheory Set
open scoped ENNReal
noncomputable section

def greenNearConstant (C : ℝ) (p l k : ℕ) := C*(2:ℝ)^(p+l)/(1-((1:ℝ)/2)^k)
def greenFarConstant (C : ℝ) (p d l : ℕ) := C*(2:ℝ)^(p+d)/((2:ℝ)^l*(1-((1:ℝ)/2)^l))
def greenMiddleConstant (C : ℝ) (p d : ℕ) := C*(2:ℝ)^(2*p+d)

theorem near_scale_factor (C D : ℝ) (p k l : ℕ) (hD : 0 < D) (hp : p=k+l) :
    ((2:ℝ)/D)^p*(C*2^p*(D/2)^k/(1-((1:ℝ)/2)^k)) =
      greenNearConstant C p l k/D^l := by
  subst p
  unfold greenNearConstant
  simp only [pow_add,div_pow]
  field_simp [hD.ne']

theorem far_scale_factor (C D : ℝ) (p d l : ℕ) (hD : 0 < D) :
    (2:ℝ)^p*(C*2^d/(2*D)^l/(1-((1:ℝ)/2)^l)) =
      greenFarConstant C p d l/D^l := by
  unfold greenFarConstant
  rw [pow_add,mul_pow,div_div]
  field_simp [hD.ne']

theorem middle_scale_factor (C D : ℝ) (p d l : ℕ) (hD : 0 < D) (h : 2*p=d+l) :
    ((2:ℝ)/D)^(2*p)*(C*(2*D)^d) = greenMiddleConstant C p d/D^l := by
  unfold greenMiddleConstant
  rw [pow_add,div_pow,mul_pow,h]
  simp only [pow_add]
  field_simp [hD.ne']

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem greenConvolution_scaled (μ : Measure X) (x y : X) (C : ℝ)
    (hxy : 0 < dist x y) (hC : 0 ≤ C) (p d k l : ℕ)
    (hp : 0 < p) (hk : 0 < k) (hl : 0 < l)
    (hd : d=p+k) (hexp : 2*p=d+l)
    (gx : ∀ r : ℝ, 0 < r → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C*r^d))
    (gy : ∀ r : ℝ, 0 < r → μ (Metric.closedBall y r) ≤ ENNReal.ofReal (C*r^d)) :
    ∫⁻ z, ENNReal.ofReal (inversePower p (dist z x)*inversePower p (dist z y)) ∂μ ≤
      ENNReal.ofReal ((2*greenNearConstant C p l k+greenFarConstant C p d l+greenMiddleConstant C p d)/(dist x y)^l) := by
  have hpk : p=k+l := by omega
  have h := greenConvolution_bound μ x y C hxy hC p d k l hp hk hl hd hexp gx gy
  simp only [← ENNReal.ofReal_mul (by positivity : 0 ≤ ((2:ℝ)/dist x y)^p),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^p),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((2:ℝ)/dist x y)^(2*p)),
    near_scale_factor C (dist x y) p k l hxy hpk,
    far_scale_factor C (dist x y) p d l hxy,
    middle_scale_factor C (dist x y) p d l hxy hexp] at h
  have hn : 0 ≤ greenNearConstant C p l k/(dist x y)^l := by
    unfold greenNearConstant
    have H : ((1:ℝ)/2)^k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hk.ne'
    positivity
  have hf : 0 ≤ greenFarConstant C p d l/(dist x y)^l := by
    unfold greenFarConstant
    have H : ((1:ℝ)/2)^l < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hl.ne'
    positivity
  have hm : 0 ≤ greenMiddleConstant C p d/(dist x y)^l := by unfold greenMiddleConstant;positivity
  rw [←ENNReal.ofReal_add hn hn,←ENNReal.ofReal_add (add_nonneg hn hn) hf,
    ←ENNReal.ofReal_add (add_nonneg (add_nonneg hn hn) hf) hm] at h
  convert h using 2
  ring

#print axioms near_scale_factor
#print axioms far_scale_factor
#print axioms middle_scale_factor
#print axioms greenConvolution_scaled
end
end KiwiLean.S0003
