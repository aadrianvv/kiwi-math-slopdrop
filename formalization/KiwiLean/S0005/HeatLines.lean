import KiwiLean.S0005.HeatRay

/-! S0005. Gaussian integration by parts on almost every horizontal
and vertical line. In either direction only one transverse offset can
bring the line through the singularity. -/
noncomputable section
namespace KiwiLean.S0005.Heat
open ProbabilityTheory MeasureTheory Filter Set Complex
set_option autoImplicit false

theorem avoid (z : ℝ) : ∀ᵐ x ∂γ, x ≠ z :=
  (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
    (show ∀ᵐ x ∂(volume : Measure ℝ), x ≠ z by simp [ae_iff])

variable (i : Mode) (z : ℂ) {r : ℝ}

theorem partX (hr : 0 < r) :
    (∫ p : Pair, (p.1:ℂ) * slope i 1 (ray z r p) ∂normalPair) =
      ∫ p, (r:ℂ) * second (2*i.p) i.k 1 (ray z r p) ∂normalPair := by
  have hf := (growSlope z 1 i).integrable hr.le
  have hg := (growTime.mul (growSecond z 1 (2*i.p) i.k)).integrable hr.le
  have hx := (growX.mul (growSlope z 1 i)).integrable hr.le
  unfold normalPair at hf hg hx ⊢
  rw [integral_prod_symm _ hx,integral_prod_symm _ hg]
  apply integral_congr_ae
  filter_upwards [hf.prod_left_ae,hg.prod_left_ae,hx.prod_left_ae,avoid (-z.im/r)]
    with y f g h off
  apply stein _ f g h
  intro x
  apply second_deriv i r (a := 1) (f := fun x => ray z r (x,y))
  · have d := (hasDerivAt_id' x).ofReal_comp
    simpa [ray,ξ] using! (((d.add_const ((y:ℂ)*I)).const_mul (r:ℂ)).const_add z)
  intro e
  have h0 := congrArg Complex.im e
  simp [ray,ξ] at h0
  exact off ((eq_div_iff hr.ne').mpr (by linarith))

theorem partY (hr : 0 < r) :
    (∫ p : Pair, (p.2:ℂ) * slope i I (ray z r p) ∂normalPair) =
      ∫ p, (r:ℂ) * second (2*i.p) i.k I (ray z r p) ∂normalPair := by
  have hf := (growSlope z I i).integrable hr.le
  have hg := (growTime.mul (growSecond z I (2*i.p) i.k)).integrable hr.le
  have hx := (growY.mul (growSlope z I i)).integrable hr.le
  unfold normalPair at hf hg hx ⊢
  rw [integral_prod _ hx,integral_prod _ hg]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae,hg.prod_right_ae,hx.prod_right_ae,avoid (-z.re/r)]
    with x f g h off
  apply stein _ f g h
  intro y
  apply second_deriv i r (a := I) (f := fun y => ray z r (x,y))
  · have d := (hasDerivAt_id' y).ofReal_comp
    simpa [ray,ξ] using! ((((d.mul_const I).const_add (x:ℂ)).const_mul (r:ℂ)).const_add z)
  intro e
  have h0 := congrArg Complex.re e
  simp [ray,ξ] at h0
  exact off ((eq_div_iff hr.ne').mpr (by linarith))

theorem gaussian_trace (hr : 0 < r) :
    (∫ p, slope i (ξ p) (ray z r p) ∂normalPair) =
      (2*r:ℂ) * (i.lap:ℂ) * ∫ p, i.H (ray z r p) ∂normalPair := by
  simp_rw [velocity_split]
  rw [integral_add ((growX.mul (growSlope z 1 i)).integrable hr.le)
    ((growY.mul (growSlope z I i)).integrable hr.le),partX i z hr,partY i z hr,
    integral_const_mul,integral_const_mul,← mul_add,← integral_add
      ((growSecond z 1 _ _).integrable hr.le) ((growSecond z I _ _).integrable hr.le)]
  simp_rw [laplace,integral_const_mul]
  ring

#print axioms gaussian_trace
end KiwiLean.S0005.Heat
