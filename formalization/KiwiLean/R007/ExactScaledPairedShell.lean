import KiwiLean.R007.ExactTruePairedShellSum
/-! Multiplicative form of the genuine two-area upper, normalized
by two lattice scales and by the square of a genuine one-pair
persistence scale. The terminal price is uniform at every integer n. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
def scaledLowUpper (q:Tilt){L:ℕ}(lp:0<L)(M s C:ℝ)(k:ℕ):Prop:=
  ∀R:ℝ,0≤R→s*(earlyLaw q lp).real (lowAt M R)≤C*(1+R)^k
theorem scaled_true_two_area_shell {M a B h:ℝ}(big:1≤M)(ap:0<a)(hp:0<h)(C D:ℝ)(L N K w v n:ℕ)(lp:0<L)
    (Np:1≤N)(Kp:1≤K)(cut:a*M≤(L:ℝ)+1)(eN:((L+2*N:ℕ):ℝ)≤C*M)(eK:((L+2*K:ℕ):ℝ)≤D*M)
    (hn:h*M≤(N:ℝ))(hk:h*M≤(K:ℝ))(w1:((2*N+w:ℕ):ℝ)≤B*M)(w2:((2*K+v:ℕ):ℝ)≤B*M)
    {s A:ℝ}(sp:0<s)(an:0≤A)(k:ℕ):
    let q:=boltzTilt M (zero_lt_one.trans_le big)
    let o:=|sideOffset q L (2*N+w) (2*K+v)|/sqrt M
    let V:=B*Temperature.macroVarianceCap a*a^2/8
    let c:=(reserveConstant C/(h*sqrt h))*(reserveConstant D/(h*sqrt h))*(1+8*exp V)
    scaledLowUpper q lp M s A k →
    s^2*((M*sqrt M)^2)*(sidePairPrice q (L+(2*N+w)) (L+(2*K+v)) n).toReal≤
       c*(A*3^k)^2*(expShellConstant (k*2) (a/2)).toReal*(1+o)^(k*2):=by
  intro q o V c low
  let e:=A/s
  have en:0≤e:=div_nonneg an sp.le
  have on:0≤o:=div_nonneg (abs_nonneg _) (sqrt_nonneg M)
  have cn:0≤c:=by dsimp only[c];have c1:0<reserveConstant C:=reserveConstant_pos C;have c2:0<reserveConstant D:=reserveConstant_pos D;positivity
  have :IsProbabilityMeasure (earlyLaw q lp):=(Measure.isProbabilityMeasure_map_iff (μ:=pairLaw q L)
      (f:=earlyTriple lp) (measurable_of_countable _).aemeasurable).mpr inferInstance
  have single(R:ℝ)(rn:0≤R):earlyLaw q lp (lowAt M R)≤ENNReal.ofReal e*ENNReal.ofReal ((1+R)^k):=by
    rw [←ENNReal.ofReal_mul en,←ENNReal.ofReal_toReal (measure_ne_top (earlyLaw q lp) (lowAt M R))]
    apply ENNReal.ofReal_le_ofReal
    change (earlyLaw q lp).real _≤e*(1+R)^k
    apply (mul_le_mul_iff_right₀ sp).mp
    calc s*(earlyLaw q lp).real (lowAt M R)≤A*(1+R)^k:=low R rn
         _=s*(e*(1+R)^k):=by dsimp only[e];field_simp
  have H:=genuine_two_side_shell_sum big ap hp C D L N K w v n lp Np Kp cut eN eK hn hk w1 w2 (ENNReal.ofReal e) k single
  have ef:=exp_shell_finite (k*2) (half_pos ap)
  have top:(ENNReal.ofReal c*(ENNReal.ofReal e*ENNReal.ofReal ((3:ℝ)^k))^2*ENNReal.ofReal ((1+o)^(k*2)))*
      expShellConstant (k*2) (a/2)≠⊤:=by finiteness
  have R:=ENNReal.toReal_mono top H
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal cn,
    ENNReal.toReal_ofReal en,ENNReal.toReal_ofReal (show 0≤(3:ℝ)^k by positivity),
    ENNReal.toReal_ofReal (show 0≤(1+o)^(k*2) by positivity)] at R
  change (M*sqrt M)^2*_≤c*(e*3^k)^2*(1+o)^(k*2)*(expShellConstant (k*2) (a/2)).toReal at R
  rw[mul_assoc]
  apply (mul_le_mul_of_nonneg_left R (sq_nonneg s)).trans_eq
  dsimp only[e];field_simp
#print axioms scaled_true_two_area_shell
end KiwiLean.R007.BlockFourier.MacroBridge
