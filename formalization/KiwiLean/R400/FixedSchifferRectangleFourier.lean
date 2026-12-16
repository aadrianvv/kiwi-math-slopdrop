import KiwiLean.R400.FixedSchifferAxisFourier
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One integration by parts in each direction: exact rectangle multiplier

For a smooth rectangular profile and the matching first and mixed
partial derivatives, apply the actual one-dimensional identity along
each axis. Fubini is justified by continuity on the compact rectangle.
The exact result is (1+i n₁)(1+i n₂), not a pointwise estimate of
a sample grid or an asserted pair of formal differentiations.
-/

namespace KiwiLean.R400.FixedSchifferRectangleFourier

open Complex Set MeasureTheory Function
open scoped Interval
open FixedSchifferFourierWeight FixedSchifferAxisFourier
noncomputable section

def rectangleMoment (n : ℤ × ℤ) (a b : ℝ) (f : ℝ→ℝ→ℂ) : ℂ :=
  ∫ x in a..b, ∫ y in a..b, axisKernel n.1 x*(axisKernel n.2 y*f x y)

def addScaledX (f fx : ℝ→ℝ→ℂ) (x y : ℝ) : ℂ := f x y+twoPi⁻¹*fx x y

private theorem rectangle_factor (n : ℤ × ℤ) (a b : ℝ) (f : ℝ→ℝ→ℂ) :
    rectangleMoment n a b f=∫ x in a..b, axisKernel n.1 x*axisMoment n.2 a b (f x) := by
  simp only [rectangleMoment,axisMoment,intervalIntegral.integral_const_mul]

private theorem rectangle_swap (n : ℤ × ℤ) (a b : ℝ) {f : ℝ→ℝ→ℂ}
    (cf : Continuous f.uncurry) :
    rectangleMoment n a b f=rectangleMoment (n.2,n.1) a b (fun y x => f x y) := by
  let G : ℝ → ℝ → ℂ := fun x y => axisKernel n.1 x*(axisKernel n.2 y*f x y)
  have cg : Continuous G.uncurry :=
    ((continuous_axisKernel n.1).comp continuous_fst).mul
      (((continuous_axisKernel n.2).comp continuous_snd).mul cf)
  have integrable : IntegrableOn G.uncurry (uIoc a b ×ˢ uIoc a b) :=
    (cg.continuousOn.integrableOn_compact ((isCompact_uIcc (a:=a) (b:=b)).prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have swap := intervalIntegral_intervalIntegral_swap integrable
  refine swap.trans ?_
  unfold rectangleMoment
  have eq (x y : ℝ) :
      G x y=axisKernel n.2 y*(axisKernel n.1 x*f x y) := by unfold G; ring
  simp_rw [eq]

private theorem rectangle_weight_y {n : ℤ × ℤ} {a b : ℝ} {f fy : ℝ→ℝ→ℂ}
    (cf : Continuous f.uncurry) (cy : Continuous fy.uncurry)
    (dy : ∀ x y, HasDerivAt (f x) (fy x y) y)
    (zeroY : ∀ x, f x a=0 ∧ f x b=0) :
    rectangleMoment n a b (addScaledX f fy)=axisWeight n.2*rectangleMoment n a b f := by
  have h (x : ℝ) : axisMoment n.2 a b (addScaledX f fy x)=
      axisWeight n.2*axisMoment n.2 a b (f x) :=
    axisMoment_weighted (cf.comp (by fun_prop : Continuous (fun y : ℝ => (x,y))))
      (cy.comp (by fun_prop : Continuous (fun y : ℝ => (x,y)))) (dy x) (zeroY x).1 (zeroY x).2
  rw [rectangle_factor,rectangle_factor]
  simp_rw [h]
  have point (x : ℝ) : axisKernel n.1 x*(axisWeight n.2*axisMoment n.2 a b (f x)) =
      axisWeight n.2*(axisKernel n.1 x*axisMoment n.2 a b (f x)) := by ring
  simp_rw [point]
  rw [intervalIntegral.integral_const_mul]

private theorem rectangle_weight_x {n : ℤ × ℤ} {a b : ℝ} {f fx : ℝ→ℝ→ℂ}
    (cf : Continuous f.uncurry) (cx : Continuous fx.uncurry)
    (dx : ∀ x y, HasDerivAt (fun u => f u y) (fx x y) x)
    (zeroX : ∀ y, f a y=0 ∧ f b y=0) :
    rectangleMoment n a b (addScaledX f fx)=axisWeight n.1*rectangleMoment n a b f := by
  have cm : Continuous (addScaledX f fx).uncurry :=
    cf.add (continuous_const.mul cx)
  have swf : Continuous (fun y x => f x y).uncurry := cf.comp continuous_swap
  have swx : Continuous (fun y x => fx x y).uncurry := cx.comp continuous_swap
  rw [rectangle_swap n a b cm, rectangle_swap n a b cf]
  exact rectangle_weight_y swf swx (fun y x => dx x y) zeroX

theorem rectangle_mixed_multiplier {n : ℤ × ℤ} {a b : ℝ} {f fx fy fxy : ℝ→ℝ→ℂ}
    (cf : Continuous f.uncurry) (cx : Continuous fx.uncurry)
    (cy : Continuous fy.uncurry) (cxy : Continuous fxy.uncurry)
    (dx : ∀ x y, HasDerivAt (fun u => f u y) (fx x y) x)
    (dy : ∀ x y, HasDerivAt (f x) (fy x y) y)
    (dxy : ∀ x y, HasDerivAt (fx x) (fxy x y) y)
    (zeroX : ∀ y, f a y=0 ∧ f b y=0)
    (zeroY : ∀ x, f x a=0 ∧ f x b=0)
    (zeroXY : ∀ x, fx x a=0 ∧ fx x b=0) :
    rectangleMoment n a b (addScaledX (addScaledX f fx) (addScaledX fy fxy)) =
      productWeight n*rectangleMoment n a b f := by
  have cm : Continuous (addScaledX f fx).uncurry := cf.add (continuous_const.mul cx)
  have cmy : Continuous (addScaledX fy fxy).uncurry := cy.add (continuous_const.mul cxy)
  have dmy (x y : ℝ) : HasDerivAt (addScaledX f fx x) (addScaledX fy fxy x y) y :=
    HasDerivAt.add (dy x y) ((dxy x y).const_mul twoPi⁻¹)
  have zeroMY (x : ℝ) : addScaledX f fx x a=0 ∧ addScaledX f fx x b=0 := by
    simp only [addScaledX,(zeroY x).1,(zeroY x).2,(zeroXY x).1,(zeroXY x).2,mul_zero,add_zero,
      and_self]
  rw [rectangle_weight_y cm cmy dmy zeroMY,rectangle_weight_x cf cx dx zeroX,productWeight]
  ring

end
end KiwiLean.R400.FixedSchifferRectangleFourier
