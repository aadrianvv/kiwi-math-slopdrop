import KiwiLean.R007.PhysicalGridDepthEnvelope
import KiwiLean.R007.OrdinaryActualEscape
/-! Bind the two independently bounded *errors*, not independent events.
The original integer, thermal step and continuum are on the SAME sample
space, and the final right-end Gaussian observation is kept distinct. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.R007.BlockApprox

def gridCutAllowance (m:ℕ)(r w:ℝ)(k:ℕ):ℝ:=sqrt 2*w*
      r^(packetDepth (Nat.log 2 m) (Nat.log 2 (min k m)))*(2/(1-(1/sqrt 2)/r))

def physicalBillAmplitude (r w:ℝ):ℝ:=(1+sqrt 2)*(sqrt 2*w)*(2/(1-(1/sqrt 2)/r))/r

theorem grid_allowance_to_wall {m k:ℕ}(kp:0<k)(km:k≤m+1){r w:ℝ}
    (ar:1/sqrt 2<r)(r1:r≤1)(wp:0≤w):
    (1+sqrt 2)*gridCutAllowance m r w k≤physicalBillAmplitude r w*
      exp (-(-log r)*endDepth (log ((m:ℝ)+1)) (log (k:ℝ))):=by
  have ap:0<(1/sqrt (2:ℝ)):=by positivity
  have rp:0<r:=ap.trans ar
  have den:0<1-(1/sqrt 2)/r:=sub_pos.mpr ((div_lt_one rp).mpr ar)
  let c:=(1+sqrt 2)*(sqrt 2*w)*(2/(1-(1/sqrt 2)/r))
  have cp:0≤c:=by dsimp only [c];positivity
  have H:=mul_le_mul_of_nonneg_left (physical_end_wall kp km rp r1) cp
  unfold gridCutAllowance physicalBillAmplitude
  simp only [neg_neg]
  calc _=c*r^(packetDepth (Nat.log 2 m) (Nat.log 2 (min k m))):=by dsimp only [c];ring
       _≤_:=H
       _=_:=by dsimp only [c];ring

theorem joint_unnormalized_error {v g u A:ℝ}{k:ℕ}(kp:0<k)
    (e₁:abs (v-sqrt 2*g)/sqrt k≤2*A)
    (e₂:abs (g-sqrt (2*(k:ℝ))*u)/sqrt k≤2*A):
    abs (sqrt (k:ℝ)*u-v/2)≤sqrt (k:ℝ)*((1+sqrt 2)*A):=by
  have S:0<sqrt (k:ℝ):=sqrt_pos.mpr (by exact_mod_cast kp)
  have t:0<sqrt (2:ℝ):=by positivity
  have T:=sq_sqrt (by norm_num:(0:ℝ)≤2)
  have E:-(v-sqrt 2*g)/2-(sqrt 2/2)*(g-sqrt (2*(k:ℝ))*u)=sqrt (k:ℝ)*u-v/2:=by
    rw [sqrt_mul (by norm_num:0≤(2:ℝ))];linear_combination (sqrt (k:ℝ)*u/2)*T
  rw [←E]
  have B:abs (-(v-sqrt 2*g)/2-(sqrt 2/2)*(g-sqrt (2*(k:ℝ))*u))≤
      abs (-(v-sqrt 2*g)/2)+abs ((sqrt 2/2)*(g-sqrt (2*(k:ℝ))*u)):=by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (-(v-sqrt 2*g)/2) (-((sqrt 2/2)*(g-sqrt (2*(k:ℝ))*u)))
  apply B.trans
  rw [abs_div,abs_neg,abs_of_pos (by norm_num:(0:ℝ)<2),abs_mul,abs_of_pos (div_pos t (by norm_num))]
  have L:abs (v-sqrt 2*g)≤(2*A)*sqrt k:=(div_le_iff₀ S).mp e₁
  have R:=mul_le_mul_of_nonneg_left ((div_le_iff₀ S).mp e₂) (div_nonneg t.le (by norm_num:0≤(2:ℝ)))
  linarith only [L,R]

theorem original_integer_joint_bill {Ω:Type*}[MeasurableSpace Ω](Q:Measure Ω)[IsFiniteMeasure Q]
    {m:ℕ}{r w:ℝ}(ar:1/sqrt 2<r)(r1:r≤1)(wp:0≤w)
    (v:ℕ→Ω→ℝ)(g:ℕ→Ω→ℝ)(U:ℝ→Ω→ℝ):
    Q.real (integerCouplingBad m (-log r) (physicalBillAmplitude r w) (fun k z=>v k z/2) U)≤
    Q.real {z|∃k:ℕ,0<k ∧ k≤m+1 ∧ 2*gridCutAllowance m r w k<abs (v k z-sqrt 2*g k z)/sqrt k}+
    Q.real {z|∃k:ℕ,0<k ∧ k≤m+1 ∧ 2*gridCutAllowance m r w k<abs (g k z-sqrt (2*(k:ℝ))*U (k:ℝ) z)/sqrt k}:=by
  apply (measureReal_mono (s₂:=_∪_) ?_ (measure_ne_top Q _)).trans (measureReal_union_le ..)
  rintro z ⟨k,kp,km,fail⟩
  by_cases a:2*gridCutAllowance m r w k<abs (v k z-sqrt 2*g k z)/sqrt k
  · exact Or.inl ⟨k,kp,km,a⟩
  · by_cases b:2*gridCutAllowance m r w k<abs (g k z-sqrt (2*(k:ℝ))*U (k:ℝ) z)/sqrt k
    · exact Or.inr ⟨k,kp,km,b⟩
    · have h:=(joint_unnormalized_error kp (not_lt.mp a) (not_lt.mp b)).trans
        (mul_le_mul_of_nonneg_left (grid_allowance_to_wall kp km ar r1 wp) (sqrt_nonneg (k:ℝ)))
      rw [←mul_assoc] at h;exact False.elim (not_lt_of_ge h fail)

#print axioms original_integer_joint_bill
end KiwiLean.R007.Gaussian
