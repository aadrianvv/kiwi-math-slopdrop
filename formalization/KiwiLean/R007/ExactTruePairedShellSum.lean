import KiwiLean.R007.ExactAllShellDecay
import KiwiLean.R007.ExactTrueShellPolynomial
import KiwiLean.R007.AllPairedCharge
/-! Genuine finite paired price after all four low wings have been
integrated out: one true early survival envelope gets squared, both
independent late lattice prices stay in place, and the disparity of
the side parameters costs only a polynomial. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
theorem genuine_two_side_shell_sum {M a B h:ℝ}(big:1≤M)(ap:0<a)(hp:0<h)(C D:ℝ)(L N K w v n:ℕ)(lp:0<L)
    (Np:1≤N)(Kp:1≤K)(cut:a*M≤(L:ℝ)+1)(eN:((L+2*N:ℕ):ℝ)≤C*M)(eK:((L+2*K:ℕ):ℝ)≤D*M)
    (hn:h*M≤(N:ℝ))(hk:h*M≤(K:ℝ))(w1:((2*N+w:ℕ):ℝ)≤B*M)(w2:((2*K+v:ℕ):ℝ)≤B*M)
    (A:ℝ≥0∞)(k:ℕ):
    let q:=boltzTilt M (zero_lt_one.trans_le big)
    let o:=|sideOffset q L (2*N+w) (2*K+v)|/sqrt M
    let V:=B*Temperature.macroVarianceCap a*a^2/8
    let c:=(reserveConstant C/(h*sqrt h))*(reserveConstant D/(h*sqrt h))*(1+8*exp V)
    (∀R:ℝ,0≤R→earlyLaw q lp (lowAt M R)≤A*ENNReal.ofReal ((1+R)^k))→
    ENNReal.ofReal ((M*sqrt M)^2) * sidePairPrice q (L+(2*N+w)) (L+(2*K+v)) n≤
      (ENNReal.ofReal c*(A*ENNReal.ofReal ((3:ℝ)^k))^2*ENNReal.ofReal ((1+o)^(k*2)))*expShellConstant (k*2) (a/2):=by
  intro q o V c low
  let μ:=(pairLaw q L).prod (pairLaw q L)
  let ν:=(tailPairLaw q L (2*N+w)).prod (tailPairLaw q L (2*K+v))
  let s:=(M*sqrt M)^2
  let E:=fun w':ArrayPair L×ArrayPair L=>late5Event (u:=2*N+w) (v:=2*K+v) n L (earlyFive lp w'.1 w'.2)
  let F:=fun w:ArrayPair L×ArrayPair L=>ENNReal.ofReal s*ν (E w)
  have ss:0≤s:=sq_nonneg _
  have cr:0≤c:=by dsimp only[c];have c1:0<reserveConstant C:=reserveConstant_pos C;have c2:0<reserveConstant D:=reserveConstant_pos D;positivity
  have P(z:ArrayPair L×ArrayPair L):F z≤ENNReal.ofReal c*ENNReal.ofReal (exp (-(a/2)*(genuineShell lp M o z:ℝ))):=by
    have H:=true_all_shell_decay big ap hp C D L N K _ _ n lp Np Kp cut eN eK hn hk w1 w2 z.1 z.2
    have Q:=ENNReal.ofReal_le_ofReal H
    change ENNReal.ofReal (s*(ν (E z)).toReal)≤ENNReal.ofReal (c*_) at Q
    rwa [ENNReal.ofReal_mul ss, ENNReal.ofReal_toReal (measure_ne_top ν _),ENNReal.ofReal_mul cr] at Q
  have O:0≤o:=div_nonneg (abs_nonneg _) (sqrt_nonneg M)
  have I:=shifted_shell_polynomial μ (genuineShell lp M o) F ((A*ENNReal.ofReal ((3:ℝ)^k))^2) (ENNReal.ofReal c) (k*2) O P (true_two_shell_polynomial q lp O A k low)
  have e:sidePairPrice q (L+(2*N+w)) (L+(2*K+v)) n = ∫⁻w,ν (E w) ∂μ:=genuine_five_price q n L (2*N+w) (2*K+v) lp
  rw[e,←lintegral_const_mul _ (measurable_of_countable (fun w=>ν (E w)))]
  exact I
#print axioms genuine_two_side_shell_sum
end KiwiLean.R007.BlockFourier.MacroBridge
