import KiwiLean.R007.ActualGaussian
/-! Read a compactly supported white-noise test exactly from three values of
 the Gaussian field. There are no endpoint errors: both exterior exponential
 tails cancel. These hyperbolic tents are local cylinder observables. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
def cellWeight (h z : ℝ) : ℝ :=
  (exp (max (h-|z|) 0/2)-exp (-(max (h-|z|) 0)/2)) / sqrt 2

theorem cell_weight_exact {h : ℝ} (hh : 0≤h) (z : ℝ) :
    (exp (h/2)+exp (-h/2))*cusp z-cusp (z-h)-cusp (z+h) = cellWeight h z := by
  have K {z : ℝ} (hz : 0≤z) : (exp (h/2)+exp (-h/2))*cusp z-cusp (z-h)-cusp (z+h) = cellWeight h z := by
    have E : exp (h/2)*exp (-z/2) = exp (-(z-h)/2) := by rw [←exp_add];congr 1;ring
    have F : exp (-h/2)*exp (-z/2) = exp (-(z+h)/2) := by rw [←exp_add];congr 1;ring
    unfold cellWeight cusp
    rw [abs_of_nonneg hz,abs_of_nonneg (add_nonneg hz hh)]
    rcases le_total h z with A|A
    · rw [abs_of_nonneg (sub_nonneg.mpr A),max_eq_right (sub_nonpos.mpr A)]
      simp only [neg_zero,zero_div,exp_zero,sub_self]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)]
      nlinarith only [E,F]
    · rw [abs_of_nonpos (sub_nonpos.mpr A),max_eq_left (sub_nonneg.mpr A),neg_neg]
      rw [show -(z-h)/2=(h-z)/2 by ring] at E
      rw [show -(h-z)/2=(z-h)/2 by ring]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)]
      nlinarith only [E,F]
  rcases le_or_gt 0 z with p|p
  · exact K p
  · have H := K (neg_nonneg.mpr p.le)
    rw [cusp_neg,show -z-h=-(z+h) by ring,show -z+h=-(z-h) by ring,
      cusp_neg,cusp_neg,show cellWeight h (-z)=cellWeight h z by simp [cellWeight]] at H
    linarith only [H]

theorem cell_weight_support {z h : ℝ} (hz : h≤|z|) : cellWeight h z=0 := by
  simp [cellWeight,max_eq_right (sub_nonpos.mpr hz)]
theorem cell_weight_positive {z h : ℝ} (hz : |z|<h) : 0<cellWeight h z := by
  unfold cellWeight
  rw [max_eq_left (sub_nonneg.mpr hz.le)]
  exact div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith))) (sqrt_pos.mpr (by norm_num))

def cellLoad (t h : ℝ) : Driving := (exp (h/2)+exp (-h/2)) • load t-load (t+h)-load (t-h)

theorem cellLoad_ae {h : ℝ} (hh : 0≤h) (t : ℝ) :
    ⇑(cellLoad t h)=ᵐ[volume] fun y => cellWeight h (y-t) := by
  let c := exp (h/2)+exp (-h/2)
  filter_upwards [Lp.coeFn_sub (c • load t-load (t+h)) (load (t-h)),
    Lp.coeFn_sub (c • load t) (load (t+h)),Lp.coeFn_smul c (load t),
    load_ae t,load_ae (t+h),load_ae (t-h)] with y A B C D E F
  change (c • load t-load (t+h)-load (t-h)) y = _
  rw [A];change (c • load t-load (t+h)) y-load (t-h) y=_
  rw [B];change (c • load t) y-load (t+h) y-load (t-h) y=_
  rw [C];change c*load t y-load (t+h) y-load (t-h) y=_
  rw [D,E,F,show y-(t+h)=(y-t)-h by ring,show y-(t-h)=(y-t)+h by ring]
  exact cell_weight_exact hh _

theorem noise_cell_readout {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (t h : ℝ) :
    ⇑(J (cellLoad t h)) =ᵐ[P] fun w =>
      (exp (h/2)+exp (-h/2))*J (load t) w-J (load (t+h)) w-J (load (t-h)) w := by
  let c := exp (h/2)+exp (-h/2)
  let A := J (load t);let B := J (load (t+h));let C := J (load (t-h))
  rw [cellLoad,map_sub,map_sub,map_smul]
  filter_upwards [Lp.coeFn_sub (c • A-B) C,Lp.coeFn_sub (c • A) B,Lp.coeFn_smul c A] with w H E F
  change (c • A-B-C) w=c*A w-B w-C w
  rw [H];change (c • A-B) w-C w=_
  rw [E];change (c • A) w-B w-C w=_
  rw [F];rfl

#print axioms cell_weight_exact
#print axioms cellLoad_ae
#print axioms noise_cell_readout
end KiwiLean.R007.Gaussian
