import KiwiLean.R033.PhysicalResampledDriftAlternating
import KiwiLean.R033.PrefixClockCylinders
import KiwiLean.R033.SpliceTwoWords
/-! After orienting the positive-mean law by negation, its negative
argument charts use the retained centered negative wall without
a symmetry premise. The even removed words have bounded alternating
drift; the untouched odd middle gives an additional favorable drift. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Finset Real

theorem shift_eval_sub (n:ℕ)(v:ℕ→ℝ)(μ x:ℝ):
    (kac n (fun j=>v j-μ)).eval x=(kac n v).eval x-μ*(∑j∈range n,x^j):=by
  simp only [kac_eval,sub_mul,sum_sub_distrib,←Finset.mul_sum]

theorem shifted_negative_prefix_advance {L:ℕ}(lp:0<L)(old fresh:ℕ→ℝ){μ κ x:ℝ}
    (mp:0<μ)(kp:0≤κ)(lo:exp (-1/((2*L:ℕ):ℝ))≤x)(hi:x≤exp (1/((2*L:ℕ):ℝ)))
    (word:(kac (2*L) fresh).eval (-x)≤ -(κ*evenMass L (-x)))
    (cap:2*exp 1*runAbs (fun j=>(-1:ℝ)^j*old j) (2*L)+μ*exp 1≤κ*((L:ℝ)*exp (-1))):
    (kac (2*L) fresh).eval (-x)≤(kac (2*L) (fun j=>old j-μ)).eval (-x):=by
  have P:=signed_prefix_clock_cap (by omega:0<2*L) old (-1) lo hi
  rw [neg_one_mul] at P
  have M:=old_alternating_prefix_bound (by omega:0<2*L) (even_two_mul L) ((exp_pos _).le.trans lo) hi
  have Q:=mul_le_mul_of_nonneg_left (le_abs_self (∑j∈range (2*L),(-x)^j)) mp.le
  have N:=mul_le_mul_of_nonneg_left M mp.le
  have S:=mul_le_mul_of_nonneg_left (clock_mass_lower lp (s:=(-1:ℝ)) (by norm_num) lo hi) kp
  rw [neg_one_mul] at S
  rw [shift_eval_sub]
  linarith only [word,(abs_le.mp P).1,Q,N,S,cap]

theorem shifted_negative_middle_upper {n H:ℕ}(even:Even n)(he:Even H)(cut:2*H≤n)
    (u:ℕ→ℝ){μ:ℝ}(mp:0<μ)(x:ℝ):
    interiorRead n H (fun j=>u j-μ) x≤|interiorRead n H u x|:=by
  unfold interiorRead
  simp only [sub_mul,sum_sub_distrib,←Finset.mul_sum]
  have P:=untouched_drift_nonneg even he cut mp x
  linarith only [P,le_abs_self (∑j∈Finset.Icc H (n-H),u j*x^j)]

theorem shifted_negative_small_replacement {n H:ℕ}(even:Even n)(he:Even H)(cut:2*H≤n)
    (u L R:ℕ→ℝ){μ:ℝ}(mp:0<μ)(x m:ℝ)
    (lm:(kac H L).eval x≤ -m)(mid:|interiorRead n H u x|<m/2)
    (high:|reflectedEnd n H R x|≤m/2):
    (kac (n+1) (threePiece n H L R (fun j=>u j-μ))).eval x<0:=by
  rw [split_prefix_words cut]
  linarith only [lm,shifted_negative_middle_upper even he cut u mp x,mid,(abs_le.mp high).2]

theorem raw_negative_shifted {n:ℕ}(even:Even n)(v:ℕ→ℝ){μ x:ℝ}(mp:0<μ)
    (old:(kac (n+1) v).eval x<0):
    (kac (n+1) (fun j=>v j-μ)).eval x<0:=by
  rw [shift_eval_sub]
  have odd:Odd (n+1):=by obtain ⟨k,h⟩:=even;exact ⟨k,by omega⟩
  exact sub_neg_of_lt (old.trans (mul_pos mp (odd.geom_sum_pos (x:=x))))

#print axioms shifted_negative_prefix_advance
#print axioms shifted_negative_small_replacement
#print axioms raw_negative_shifted
end KiwiLean.R033
