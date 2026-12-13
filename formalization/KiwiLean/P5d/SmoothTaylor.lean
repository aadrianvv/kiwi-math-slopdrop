import KiwiLean.P5d.SmoothBudget

/-! A relative Lindeberg comparison. The signed linear term and the
quadratic correction are the exact log-likelihood of a Gaussian
translate. No bounded-step assumption is used in the Taylor estimate. -/
namespace KiwiLean.P5d.Smooth
open MeasureTheory Real Filter
noncomputable section

def poly (a b : ℝ) := 1 + a + a^2/2 - b

theorem tilt_remainder {a b u : ℝ} (ha : |a| ≤ u) (hb : 0 ≤ b) (hb' : b ≤ u^2) :
    |exp (a-b) - poly a b| ≤ 32*u^3*exp u := by
  have hu : 0 ≤ u := (abs_nonneg _).trans ha
  have hae : a^2 ≤ u^2 := by rw [← sq_abs]; gcongr
  have h₁ := Real.one_le_exp_iff.mpr hu
  by_cases hs : u ≤ 1/2
  · have hh : |a-b| ≤ 2*u := by
      rw [abs_le]
      constructor <;> nlinarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,hu,hs,hb,hb']
    have ht := Real.exp_bound (x := a-b) (n := 3)
      (hh.trans (by linarith only [hs])) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at ht
    have hc := pow_le_pow_left₀ (abs_nonneg _) hh 3
    have he : |exp (a-b) - (1+(a-b)+(a-b)^2/2)| ≤ 8*u^3 := by
      linarith only [ht,hc,pow_nonneg (abs_nonneg (a-b)) 3]
    have hbu := mul_le_mul_of_nonneg_right hb' hu
    have hab := mul_le_mul_of_nonneg_right (abs_le.mp ha).2 hb
    have hab' := mul_le_mul_of_nonneg_right (abs_le.mp ha).1 hb
    have hbb : b*b ≤ u*b := mul_le_mul_of_nonneg_right
      (hb'.trans (by nlinarith only [hu,hs])) hb
    refine le_trans (b := 32*u^3) ?_ (le_mul_of_one_le_right (by positivity) h₁)
    unfold poly
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,hbu,hab,hab',hbb,
      sq_nonneg b,pow_nonneg hu 3]
  · have hh : 1/2 < u := lt_of_not_ge hs
    have hu₂ : u ≤ 2*u^2 := by nlinarith only [hu,hh]
    have hu₃ : u^2 ≤ 2*u^3 := by nlinarith only [mul_le_mul_of_nonneg_right hh.le (sq_nonneg u)]
    have h₂ : exp (a-b) ≤ exp u := exp_le_exp.mpr
      (by linarith only [(abs_le.mp ha).2,hb])
    have h₃ : 8*u^3*exp u ≥ exp u := le_mul_of_one_le_left (exp_pos _).le
      (by linarith only [hh,hu₂,hu₃])
    have h₄ : 24*u^3 ≤ 24*u^3*exp u := le_mul_of_one_le_right (by positivity) h₁
    unfold poly
    rw [abs_le]
    constructor <;> linarith only [hh,hu₂,hu₃,h₂,h₃,h₄,exp_pos (a-b),hae,sq_nonneg a,
      (abs_le.mp ha).1,(abs_le.mp ha).2,hb,hb']

variable {d : ℕ} {μ ν : ProbabilityMeasure (VectorD d)} {c M t : ℝ}

def weight (c : ℝ) (x : VectorD d) := (1+‖x‖^2+‖x‖^3)*exp (c*‖x‖)

structure Budget (μ : ProbabilityMeasure (VectorD d)) (c M : ℝ) : Prop where
  pos : 0 < c
  mass : Integrable (weight c) (μ : Measure (VectorD d))
  cost : (∫ x, weight c x ∂(μ : Measure (VectorD d))) ≤ M

theorem Budget.exp_le (_h : Budget μ c M) (x : VectorD d) :
    exp (c*‖x‖) ≤ weight c x := by
  exact le_mul_of_one_le_left (exp_pos _).le
    (by linarith only [sq_nonneg ‖x‖,pow_nonneg (norm_nonneg x) 3])

def kernel (μ : ProbabilityMeasure (VectorD d)) (a b : VectorD d → ℝ) :=
  ∫ x, exp (a x-b x) ∂(μ : Measure (VectorD d))

theorem Budget.tilt_integrable (h : Budget μ c M) {a b : VectorD d → ℝ}
    (hma : Measurable a) (hmb : Measurable b)
    (ht : t ≤ c) (ha : ∀ x, |a x| ≤ t*‖x‖) (hb : ∀ x, 0 ≤ b x) :
    Integrable (fun x ↦ exp (a x-b x)) (μ : Measure (VectorD d)) := by
  apply h.mass.mono' (by fun_prop)
  refine Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact le_trans (exp_le_exp.mpr ((sub_le_self _ (hb x)).trans
    ((le_abs_self _).trans ((ha x).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg x))))))
    (h.exp_le x)

theorem Budget.error (h : Budget μ c M) {a b : VectorD d → ℝ}
    (hma : Measurable a) (hmb : Measurable b)
    (hi : Integrable (fun x ↦ poly (a x) (b x)) (μ : Measure (VectorD d)))
    (ht₀ : 0 ≤ t) (ht : t ≤ c) (ha : ∀ x, |a x| ≤ t*‖x‖)
    (hb : ∀ x, 0 ≤ b x) (hb' : ∀ x, b x ≤ (t*‖x‖)^2) :
    |kernel μ a b - ∫ x, poly (a x) (b x) ∂(μ : Measure (VectorD d))| ≤ 32*t^3*M := by
  unfold kernel
  rw [← integral_sub (h.tilt_integrable hma hmb ht ha hb) hi,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h.mass.const_mul (32*t^3)) ?_).trans ?_
  · refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs]
    refine (tilt_remainder (ha x) (hb x) (hb' x)).trans ?_
    calc
      _ = 32*t^3 * (‖x‖^3*exp (t*‖x‖)) := by ring
      _ ≤ _ := by
        unfold weight
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (by linarith only [sq_nonneg ‖x‖] : ‖x‖^3 ≤ 1+‖x‖^2+‖x‖^3)
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (norm_nonneg x)))
          (exp_pos _).le (by positivity)) (by positivity)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.cost (by positivity)

theorem Budget.kernel_floor (h : Budget μ c M) {a b : VectorD d → ℝ}
    (hi : Integrable a (μ : Measure (VectorD d)))
    (hz : (∫ x, a x ∂(μ : Measure (VectorD d))) = 0)
    (he : Integrable (fun x ↦ exp (a x-b x)) (μ : Measure (VectorD d)))
    (hb : ∀ x, b x ≤ (t*‖x‖)^2) (hs : t^2*M ≤ 1/2) :
    1/2 ≤ kernel μ a b := by
  have hh : (∫ x, 1 + a x - t^2*weight c x ∂(μ : Measure (VectorD d))) ≤ kernel μ a b := by
    refine integral_mono (((integrable_const _).add hi).sub (h.mass.const_mul _)) he ?_
    intro x
    have hw : ‖x‖^2 ≤ weight c x := by
      refine le_trans (b := 1+‖x‖^2+‖x‖^3)
        (by linarith only [pow_nonneg (norm_nonneg x) 3]) ?_
      exact le_mul_of_one_le_right (by positivity)
        (one_le_exp_iff.mpr (mul_nonneg h.pos.le (norm_nonneg x)))
    have hh := hb x
    rw [mul_pow] at hh
    change 1 + a x - t^2 * weight c x ≤ _
    linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg t),hh,add_one_le_exp (a x-b x)]
  have hs₁ : Integrable (fun x ↦ 1 + a x) (μ : Measure (VectorD d)) :=
    (integrable_const _).add hi
  rw [integral_sub hs₁ (h.mass.const_mul _),
    integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    hz,integral_const_mul] at hh
  linarith only [hh,hs,mul_le_mul_of_nonneg_left h.cost (sq_nonneg t)]

#print axioms tilt_remainder
#print axioms Budget.error
#print axioms Budget.kernel_floor
end
end KiwiLean.P5d.Smooth