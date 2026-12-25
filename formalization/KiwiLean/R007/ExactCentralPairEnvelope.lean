import KiwiLean.R007.ExactJointRankedTop
/-! Globalizing the double-side envelope costs no rarity estimate off
the physical Durfee band. If either side is a fixed proportion off
center, its own standardized coordinate grows as sqrt M. Increasing
the unimportant polynomial degree pays for even the crude bound one
on the genuine conditional comparison probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT
open scoped ENNReal NNReal Topology

theorem sideScale_eq_power (θ:ℝ)(n:ℕ):twoSideScale θ n=(temperature n)^(2*θ+3):=by
  rw [twoSideScale,originalScale,mul_pow,Real.sq_sqrt (temperature_pos n).le,rpow_add (temperature_pos n)]
  rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast];ring

theorem typical_pair_envelope_suffices (θ δ:ℝ)(dp:0<δ)(k:ℕ){K:ℝ}(kp:0≤K)
    (mid:∀ᶠn in atTop,∀d e,|loc (temperature n) d|<δ*sqrt (temperature n)→
       |loc (temperature n) e|<δ*sqrt (temperature n)→
       trueScaledPair θ n d e≤K*(1+|loc (temperature n) d|)^k*(1+|loc (temperature n) e|)^k):
    ∃q:ℕ,∃B:ℝ,0≤B ∧ JointPolynomialBound θ q B:=by
  obtain ⟨l,hl⟩:=exists_nat_ge (2*θ+3)
  let A:=1/δ
  let B:=max K (A^(2*l))
  have az:0≤A:=by dsimp[A];positivity
  have Bp:0≤B:=kp.trans (le_max_left ..)
  refine ⟨k+2*l,B,Bp,?_⟩
  filter_upwards [mid,temperature_large.eventually_ge_atTop 1] with n hn big
  intro d e
  let M:=temperature n;let x:=loc M d;let y:=loc M e
  let P:=(1+|x|)*(1+|y|)
  have a1:1≤1+|x|:=by linarith only[abs_nonneg x]
  have b1:1≤1+|y|:=by linarith only[abs_nonneg y]
  have p1:1≤P:=by simpa only[one_mul] using mul_le_mul a1 b1 zero_le_one (zero_le_one.trans a1)
  have xP:|x|≤P:=(by linarith only[abs_nonneg x]:|x|≤1+|x|).trans (le_mul_of_one_le_right (zero_le_one.trans a1) b1)
  have yP:|y|≤P:=(by linarith only[abs_nonneg y]:|y|≤1+|y|).trans (le_mul_of_one_le_left (zero_le_one.trans b1) a1)
  change trueScaledPair θ n d e≤B*(1+|x|)^(k+2*l)*(1+|y|)^(k+2*l)
  rw [mul_assoc,←mul_pow]
  by_cases c:(|x|<δ*sqrt M ∧ |y|<δ*sqrt M)
  · have H:=hn d e c.1 c.2
    change trueScaledPair θ n d e≤K*(1+|x|)^k*(1+|y|)^k at H
    rw [mul_assoc,←mul_pow] at H
    exact H.trans (mul_le_mul (le_max_left ..) (pow_le_pow_right₀ p1 (by omega))
      (pow_nonneg (zero_le_one.trans p1) _) Bp)
  · have outside:δ*sqrt M≤P:=by
      push Not at c
      by_cases h:|x|<δ*sqrt M
      · exact (c h).trans yP
      · exact (le_of_not_gt h).trans xP
    have root:sqrt M≤A*P:=by
      change sqrt M≤(1/δ)*P
      rw [one_div,mul_comm,←div_eq_mul_inv]
      exact (le_div_iff₀ dp).mpr ((mul_comm ..).trans_le outside)
    have cap:trueScaledPair θ n d e≤twoSideScale θ n:=by
      apply mul_le_of_le_one_right (by rw [sideScale_eq_power];exact rpow_nonneg (temperature_pos n).le _) 
      change ((pairLaw (originalTilt n) d).prod (pairLaw (originalTilt n) e)).real _≤1
      exact measureReal_le_one
    apply cap.trans
    rw [sideScale_eq_power]
    have H:M^(2*θ+3)≤M^l:=by simpa only[rpow_natCast] using rpow_le_rpow_of_exponent_le big hl
    have V:(sqrt M)^(2*l)=M^l:=by rw[pow_mul,sq_sqrt (temperature_pos n).le]
    apply H.trans;rw [←V]
    have G:=pow_le_pow_left₀ (sqrt_nonneg M) root (2*l)
    rw [mul_pow] at G
    exact G.trans (mul_le_mul (le_max_right ..) (pow_le_pow_right₀ p1 (by omega))
      (pow_nonneg (zero_le_one.trans p1) _) Bp)

#print axioms typical_pair_envelope_suffices
end KiwiLean.R007.BlockFourier.Temperature

