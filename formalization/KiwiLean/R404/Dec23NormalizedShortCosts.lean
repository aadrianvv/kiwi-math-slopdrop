import KiwiLean.R404.Dec23PhysicalSparseMeans
/-! Bound the joint cost of suppressing close terminal pairs and of using
a coarse remote-disk guard, after spatial root averaging. No upper bound
on the outer aperture enters this estimate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Real MeasureTheory
open scoped Classical ENNReal

theorem both_short_costs (I W:Finset Site)(p:Set.Icc (0:ℝ) 1)(m n:ℕ){K b c R:ℝ}
    (ip:0<(I.card:ℝ))(K0:0≤K)(b0:0≤b)(c0:0≤c)(rp:0<R)
    (hm:(m:ℝ)+1≤b*R)(hn:(n:ℝ)+1≤c*R)
    (arms:∀z:Site,∀j:ℕ,0<j→j≤max m n→(siteLaw p).real (fullPlaneArm z j)≤K*(j:ℝ)^(-armExponent)):
    R^2/(I.card:ℝ)*((R^(-volumeExponent))^2*(∫w,nearRootPairs I W m w+nearRootPairs I W n w ∂siteLaw p))≤
      (armPairConstant K*8)*(b^(2-2*armExponent)+c^(2-2*armExponent)):=by
  have A:=normalized_short_pair_cost I W p m K0 b0 rp hm (fun z j jp low=>arms z j jp (low.trans (le_max_left _ _)))
  have B:=normalized_short_pair_cost I W p n K0 c0 rp hn (fun z j jp low=>arms z j jp (low.trans (le_max_right _ _)))
  rw [integral_add (integrable_nearRootPairs p I W m) (integrable_nearRootPairs p I W n),mul_add]
  calc _ ≤ (R^2/(I.card:ℝ))*(((I.card:ℝ)/R^2*(armPairConstant K*8)*b^(2-2*armExponent))+
             ((I.card:ℝ)/R^2*(armPairConstant K*8)*c^(2-2*armExponent))):=
           mul_le_mul_of_nonneg_left (add_le_add A B) (div_nonneg (sq_nonneg _) ip.le)
       _ = _ :=by field_simp [rp.ne',ip.ne'];ring

#print axioms both_short_costs
end KiwiLean.R404.Triangular.RecordCross
end
