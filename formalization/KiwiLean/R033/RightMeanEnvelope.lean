import KiwiLean.R033.RightMomentGeometry
import Mathlib.Probability.Moments.Variance
/-! First-moment control of the entire simultaneous right-window
discrepancy on an arbitrary coupling. No independence of marks is needed;
only their true second moments are used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Filter Real Finset MeasureTheory ProbabilityTheory

theorem mean_price_from_square {X:Type*}[MeasurableSpace X](μ:Measure X)[IsProbabilityMeasure μ]
    {D:X→ℝ}(m:Measurable D)(J:Integrable (fun x=>D x^2) μ){C p:ℝ}{i:ℕ}
    (H:(∫x,D x^2 ∂μ)≤C/((i:ℝ)+1)^p):
    Integrable D μ ∧ (∫x,D x ∂μ)≤sqrt C/((i:ℝ)+1)^(p/2):=by
  have M:MemLp D 2 μ:=(memLp_two_iff_integrable_sq m.aestronglyMeasurable).2 J
  have V:=variance_nonneg D μ
  rw [variance_eq_sub M] at V
  have A: (∫x,D x ∂μ)^2 ≤ ∫x,D x^2 ∂μ:=sub_nonneg.mp V
  have B:=Real.le_sqrt_of_sq_le (A.trans H)
  have ip:0≤(i:ℝ)+1:=by positivity
  have t:0≤C:=by
    by_contra! h
    exact (not_lt.mpr (sq_nonneg (∫x,D x ∂μ))) ((A.trans H).trans_lt (div_neg_of_neg_of_pos h (rpow_pos_of_pos (by positivity) _)))
  have den:sqrt (((i:ℝ)+1)^p)=((i:ℝ)+1)^(p/2):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul ip,show p*(1/2)=p/2 by ring]
  rw [Real.sqrt_div t,den] at B
  exact ⟨M.integrable (by norm_num),B⟩

theorem right_mean_envelope {p:ℝ}(p0:0≤p):
    ∃A:ℝ,0≤A ∧ ∀{X:Type}[MeasurableSpace X](μ:Measure X)[IsProbabilityMeasure μ]
      (D:ℕ→X→ℝ)(_m:∀i,Measurable (D i)){C:ℝ}(_c0:0≤C)
      (_I:∀i,Integrable (fun x=>D i x^2) μ)(_J:∀i,(∫x,D i x^2 ∂μ)≤C/((i:ℝ)+1)^p)
      {R:ℝ}{n:ℕ},(2:ℝ)^n≤R→
      (∫x,∑i∈range n,sqrt (2*(2:ℝ)^i)/sqrt R*D i x ∂μ)≤sqrt C*A/(((n-1:ℕ):ℝ)+1)^(p/2):=by
  obtain ⟨A,a,K⟩:=right_moment_convolution (show 0≤p/2 by linarith)
  refine ⟨A,a,?_⟩
  intro X mX μ hμ D m C _c0 I J R n H
  have price(i:ℕ):=mean_price_from_square μ (m i) (I i) (J i)
  rw [integral_finsetSum (range n) (fun i _=>(price i).1.const_mul _)]
  simp_rw [integral_const_mul]
  have PT(i:ℕ):0≤sqrt (2*(2:ℝ)^i)/sqrt R:=div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  calc _ ≤ (∑i∈range n,sqrt C*(sqrt (2*(2:ℝ)^i)/sqrt R/((i:ℝ)+1)^(p/2))):=by
             apply Finset.sum_le_sum
             intro i _
             exact (mul_le_mul_of_nonneg_left (price i).2 (PT i)).trans_eq (by ring)
       _ = sqrt C*(∑i∈range n,sqrt (2*(2:ℝ)^i)/sqrt R/((i:ℝ)+1)^(p/2)):=(Finset.mul_sum ..).symm
       _ ≤ _ :=(mul_le_mul_of_nonneg_left (K H) (sqrt_nonneg _)).trans_eq (by ring)
#print axioms right_mean_envelope
end KiwiLean.R033
