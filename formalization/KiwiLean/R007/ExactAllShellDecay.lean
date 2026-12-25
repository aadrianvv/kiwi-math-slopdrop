import KiwiLean.R007.ExactNormalizedTailPrice
import KiwiLean.R007.ExactPhysicalToleranceShells
/-! Unconditional finite two-lattice shell upper, also for the
zero-cost shell where a negative tolerance is not forced. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
theorem true_late_shape_atom_cap {M:ℝ}(mp:0<M)(C:ℝ)(L N w n:ℕ)(Np:1≤N)(endp:((L+2*N:ℕ):ℝ)≤C*M)(x:ArrayPair L):
    tailPairLaw (boltzTilt M mp) L (2*N+w) (lateFiber n x)≤atomFee C N:=by
  simpa only[mem_univ,true_and,ofPred_mem_eq,measure_univ,mul_one] using 
    late_shape_first M mp C L N w n Np endp x univ

theorem true_late_scaled_cap {M h:ℝ}(mp:0<M)(hp:0<h)(C D:ℝ)(L N K w v n:ℕ)(lp:0<L)
    (Np:1≤N)(Kp:1≤K)(eN:((L+2*N:ℕ):ℝ)≤C*M)(eK:((L+2*K:ℕ):ℝ)≤D*M)
    (hn:h*M≤(N:ℝ))(hk:h*M≤(K:ℝ))(x y:ArrayPair L):
    let q:=boltzTilt M mp
    (M*sqrt M)^2*((tailPairLaw q L (2*N+w)).prod (tailPairLaw q L (2*K+v))).real (late5Event n L (earlyFive lp x y))≤
      (reserveConstant C/(h*sqrt h))*(reserveConstant D/(h*sqrt h)):=by
  intro q
  have B:=scaled_two_atom_bill ((tailPairLaw q L (2*N+w)).prod (tailPairLaw q L (2*K+v)))
     (late5Event n L (earlyFive lp x y)) mp hp hp C D N K hn hk (zero_le_one:0≤(1:ℝ)) ?_
  · simpa only[mul_one] using B
  · rw[actual_five_marks,ENNReal.ofReal_one,mul_one]
    exact (measure_mono inter_subset_left).trans (by rw [Measure.prod_prod];exact mul_le_mul' (true_late_shape_atom_cap mp C L N w n Np eN x) (true_late_shape_atom_cap mp D L K v n Kp eK y))

theorem true_all_shell_decay {M a B h:ℝ}(big:1≤M)(ap:0<a)(hp:0<h)(C D:ℝ)(L N K w v n:ℕ)(lp:0<L)
    (Np:1≤N)(Kp:1≤K)(cut:a*M≤(L:ℝ)+1)(eN:((L+2*N:ℕ):ℝ)≤C*M)(eK:((L+2*K:ℕ):ℝ)≤D*M)
    (hn:h*M≤(N:ℝ))(hk:h*M≤(K:ℝ))(w1:((2*N+w:ℕ):ℝ)≤B*M)(w2:((2*K+v:ℕ):ℝ)≤B*M)(x y:ArrayPair L):
    let q:=boltzTilt M (zero_lt_one.trans_le big)
    let o:=|sideOffset q L (2*N+w) (2*K+v)|/sqrt M
    let j:=genuineShell lp M o (x,y)
    let A:=(reserveConstant C/(h*sqrt h))*(reserveConstant D/(h*sqrt h))
    let V:=B*Temperature.macroVarianceCap a*a^2/8
    (M*sqrt M)^2*((tailPairLaw q L (2*N+w)).prod (tailPairLaw q L (2*K+v))).real (late5Event n L (earlyFive lp x y))
       ≤A*(1+8*exp V)*exp (-(a/2)*(j:ℝ)):=by
  intro q o j A V
  have mp:=zero_lt_one.trans_le big;have sp:=sqrt_pos.mpr mp
  have az:0≤A:=mul_nonneg (div_nonneg (reserveConstant_pos _).le (by positivity)) (div_nonneg (reserveConstant_pos _).le (by positivity))
  by_cases Z:j=0
  · rw[Z,Nat.cast_zero,mul_zero,exp_zero,mul_one]
    apply (true_late_scaled_cap mp hp C D L N K w v n lp Np Kp eN eK hn hk x y).trans
    nlinarith only[mul_nonneg az (exp_pos V).le]
  have H:=shell_cost (D:=o) (x:=(earlyFive lp x y).1.1/sqrt M) (y:=(earlyFive lp x y).1.2/sqrt M) (Nat.pos_of_ne_zero Z)
  have E(u v:ℝ):min (u/sqrt M) (v/sqrt M)=min u v/sqrt M:=by
    rcases le_total u v with uv|vu
    · rw [min_eq_left uv,min_eq_left (div_le_div_of_nonneg_right uv sp.le)]
    · rw [min_eq_right vu,min_eq_right (div_le_div_of_nonneg_right vu sp.le)]
  rw[E] at H
  have H':min (earlyFive lp x y).1.1 (earlyFive lp x y).1.2≤-(2*((j:ℝ)*sqrt M)+|sideOffset q L (2*N+w) (2*K+v)|):=by
    have Q:=(div_le_iff₀ sp).mp H
    change min _ _≤-(o+2*(j:ℝ))*sqrt M at Q
    have D':o*sqrt M=|sideOffset q L (2*N+w) (2*K+v)|:=div_mul_cancel₀ _ sp.ne'
    linarith only[Q,D']
  have K:=normalized_true_tolerance_tail big ap hp C D L N K w v n lp Np Kp cut eN eK hn hk w1 w2 x y H'
  have ee:exp (V-a*j/2)=exp V*exp (-(a/2)*(j:ℝ)):=by rw [←exp_add];congr 1;ring
  change _≤A*(8*exp (V-a*j/2)) at K
  rw [ee] at K
  apply K.trans
  nlinarith only[mul_nonneg az (exp_pos (-(a/2)*(j:ℝ))).le]
#print axioms true_all_shell_decay
end KiwiLean.R007.BlockFourier.MacroBridge
