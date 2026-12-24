import KiwiLean.P5d.SmoothMoments

/-! Exact cancellation of the first two moments in the Gaussian
translate likelihood, uniformly on the central region. -/
namespace KiwiLean.P5d.Smooth
open MeasureTheory Real Filter Matrix Finset
noncomputable section

variable {d : ℕ} {S A : Matrix (Fin d) (Fin d) ℝ}
  {μ ν : ProbabilityMeasure (VectorD d)} {c M t s : ℝ} {z : VectorD d}

def Agree (μ ν : ProbabilityMeasure (VectorD d)) (f : VectorD d → ℝ) : Prop :=
  Integrable f (μ : Measure (VectorD d)) ∧ Integrable f (ν : Measure (VectorD d)) ∧
  (∫ x, f x ∂(μ : Measure (VectorD d))) = ∫ x, f x ∂(ν : Measure (VectorD d))

variable {f g : VectorD d → ℝ}

theorem Agree.add (h : Agree μ ν f) (j : Agree μ ν g) :
    Agree μ ν (fun x ↦ f x + g x) := by
  refine ⟨h.1.add j.1,h.2.1.add j.2.1,?_⟩
  rw [integral_add h.1 j.1,integral_add h.2.1 j.2.1,h.2.2,j.2.2]

theorem Agree.sub (h : Agree μ ν f) (j : Agree μ ν g) :
    Agree μ ν (fun x ↦ f x - g x) := by
  refine ⟨h.1.sub j.1,h.2.1.sub j.2.1,?_⟩
  rw [integral_sub h.1 j.1,integral_sub h.2.1 j.2.1,h.2.2,j.2.2]

theorem Agree.scale (h : Agree μ ν f) (a : ℝ) :
    Agree μ ν (fun x ↦ a * f x) := by
  refine ⟨h.1.const_mul _,h.2.1.const_mul _,?_⟩
  rw [integral_const_mul,integral_const_mul,h.2.2]

theorem agree_sum {I : Type} [Fintype I] {F : I → VectorD d → ℝ}
    (h : ∀ i, Agree μ ν (F i)) : Agree μ ν (fun x ↦ ∑ i, F i x) := by
  refine ⟨integrable_finsetSum _ (fun i _ ↦ (h i).1),
    integrable_finsetSum _ (fun i _ ↦ (h i).2.1),?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ (h i).1),
    integral_finsetSum _ (fun i _ ↦ (h i).2.1)]
  exact sum_congr rfl fun i _ ↦ (h i).2.2

def drift (A : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (z x : VectorD d) :=
  s * (z ⬝ᵥ A *ᵥ x)

def tax (A : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (x : VectorD d) :=
  (s^2/2) * (x ⬝ᵥ A *ᵥ x)

theorem Moments.drift_zero (h : Moments μ S) (A : Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ) (z : VectorD d) :
    Integrable (drift A s z) (μ : Measure (VectorD d)) ∧
      (∫ x, drift A s z x ∂(μ : Measure (VectorD d))) = 0 := by
  let v := z ᵥ* A
  have he : drift A s z = fun x ↦ s * ∑ i, v i * x i := by
    funext x
    rw [drift,dotProduct_mulVec]
    rfl
  rw [he]
  refine ⟨(integrable_finsetSum _ (fun i _ ↦ (h.first i).const_mul (v i))).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ (h.first i).const_mul (v i))]
  simp only [integral_const_mul,h.mean,mul_zero,sum_const_zero]

theorem agree_poly (h : Moments μ S) (j : Moments ν S)
    (A : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (z : VectorD d) :
    Agree μ ν (fun x ↦ poly (drift A s z x) (tax A s x)) := by
  have hp (i j' : Fin d) : Agree μ ν (fun x ↦ x i * x j') :=
    ⟨h.second _ _,j.second _ _,(h.cov _ _).trans (j.cov _ _).symm⟩
  have hu : Agree μ ν (fun _ ↦ 1) := ⟨integrable_const _,integrable_const _,by simp⟩
  have hl : Agree μ ν (drift A s z) := ⟨(h.drift_zero _ _ _).1,(j.drift_zero _ _ _).1,
    (h.drift_zero _ _ _).2.trans (j.drift_zero _ _ _).2.symm⟩
  have hq : Agree μ ν (tax A s) := by
    have he : tax A s = fun x ↦ (s^2/2) * ∑ b, ∑ a, A a b * (x a*x b) := by
      funext x
      rw [tax,dot_mulVec_eq_sum_sum]
      refine congrArg ((s^2/2)*·) (sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ ?_)
      ring
    rw [he]
    exact (agree_sum (fun b ↦ agree_sum (fun a ↦ (hp a b).scale (A a b)))).scale _
  have hs : Agree μ ν (fun x ↦ (drift A s z x)^2/2) := by
    let v := z ᵥ* A
    have he : (fun x ↦ (drift A s z x)^2/2) =
        fun x ↦ (s^2/2) * ∑ a, ∑ b, (v a*v b)*(x a*x b) := by
      funext x
      rw [drift,dotProduct_mulVec,mul_pow,show ∀ u : ℝ, s^2*u^2/2 = s^2/2*(u*u)
        by intro u; ring]
      change _ * ((∑ a, v a*x a)*(∑ b, v b*x b)) = _
      rw [sum_mul]
      refine congrArg ((s^2/2)*·) (sum_congr rfl fun a _ ↦ ?_)
      rw [mul_sum]
      exact sum_congr rfl fun b _ ↦ by ring
    rw [he]
    exact (agree_sum (fun a ↦ agree_sum (fun b ↦ (hp a b).scale (v a*v b)))).scale _
  exact ((hu.add hl).add hs).sub hq

theorem drift_measurable (A : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (z : VectorD d) :
    Measurable (drift A s z) :=
  (continuous_const.mul (continuous_const.dotProduct
    (continuous_const.matrix_mulVec continuous_id))).measurable

theorem tax_measurable (A : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) :
    Measurable (tax A s) :=
  (continuous_const.mul (continuous_id.dotProduct
    (continuous_const.matrix_mulVec continuous_id))).measurable

theorem tax_nonneg (hA : A.PosSemidef) (s : ℝ) (x : VectorD d) : 0 ≤ tax A s x := by
  apply mul_nonneg (by positivity)
  simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg x

theorem central_ratio (h : Moments μ S) (j : Moments ν S) (hμ : Budget μ c M)
    (hν : Budget ν c M) (hA : A.PosSemidef) (ht₀ : 0 ≤ t) (ht : t ≤ c)
    (hs : t^2*M ≤ 1/2) (ha : ∀ x, |drift A s z x| ≤ t*‖x‖)
    (hb : ∀ x, tax A s x ≤ (t*‖x‖)^2) :
    kernel μ (drift A s z) (tax A s) ≤
      (1+128*t^3*M)*kernel ν (drift A s z) (tax A s) := by
  have hm := drift_measurable A s z
  have hn := tax_measurable A s
  have hq := tax_nonneg hA s
  have he := agree_poly h j A s z
  have h₁ := hμ.error hm hn he.1 ht₀ ht ha hq hb
  have h₂ := hν.error hm hn he.2.1 ht₀ ht ha hq hb
  rw [he.2.2] at h₁
  have hp := j.drift_zero A s z
  have hl := hν.kernel_floor hp.1 hp.2 (hν.tilt_integrable hm hn ht ha hq) hb hs
  have hM : 0 ≤ M := le_trans (integral_nonneg (fun _ ↦ by unfold weight; positivity)) hν.cost
  have hh := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 128*t^3*M)
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,hh]

#print axioms agree_poly
#print axioms central_ratio
end
end KiwiLean.P5d.Smooth