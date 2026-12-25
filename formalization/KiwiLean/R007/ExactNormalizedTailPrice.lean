import KiwiLean.R007.ExactCentralActualFees
import KiwiLean.R007.ExactFourWingMesh
/-! Bind the two-lattice atom estimate to its actual M^3
normalization. In particular neither the negative-entrance cutoff nor the
mesh price carries a hidden power of M when the two exact areas are
imposed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix Temperature
open scoped ENNReal Topology
theorem scaled_two_atom_bill {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(U:Set Ω)
    {M a b:ℝ}(mp:0<M)(ap:0<a)(bp:0<b)(C D:ℝ)(N K:ℕ)
    (nk:a*M≤(N:ℝ))(kk:b*M≤(K:ℝ)){X:ℝ}(xp:0≤X)
    (price:μ U≤(atomFee C N*atomFee D K)*ENNReal.ofReal X):
    (M*sqrt M)^2*μ.real U ≤ (reserveConstant C/(a*sqrt a))*(reserveConstant D/(b*sqrt b))*X:=by
  have fN:(atomFee C N)≠∞:=ENNReal.ofReal_ne_top
  have fK:(atomFee D K)≠∞:=ENNReal.ofReal_ne_top
  have P:=ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top fN fK) ENNReal.ofReal_ne_top) price
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal xp] at P
  have S:0≤M*sqrt M:=mul_nonneg mp.le (sqrt_nonneg _)
  have f:=true_fee mp ap C N nk;have g:=true_fee mp bp D K kk
  calc _≤(M*sqrt M)^2*((atomFee C N).toReal*(atomFee D K).toReal*X):=mul_le_mul_of_nonneg_left P (sq_nonneg _)
       _=((M*sqrt M)*(atomFee C N).toReal)*((M*sqrt M)*(atomFee D K).toReal)*X:=by ring
       _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul f g (mul_nonneg S ENNReal.toReal_nonneg)
              (div_nonneg (reserveConstant_pos C).le (mul_pos ap (sqrt_pos.mpr ap)).le)) xp

theorem normalized_true_tolerance_tail {M a B R h:ℝ}(big:1≤M)(ap:0<a)(hp:0<h)(C D:ℝ)
    (L N K w v n:ℕ)(lp:0<L)(Np:1≤N)(Kp:1≤K)(cut:a*M≤(L:ℝ)+1)
    (eN:((L+2*N:ℕ):ℝ)≤C*M)(eK:((L+2*K:ℕ):ℝ)≤D*M)(hn:h*M≤(N:ℝ))(hk:h*M≤(K:ℝ))
    (w1:((2*N+w:ℕ):ℝ)≤B*M)(w2:((2*K+v:ℕ):ℝ)≤B*M)(x y:ArrayPair L)
    (low:min (earlyFive lp x y).1.1 (earlyFive lp x y).1.2 ≤
        -(2*(R*sqrt M)+|sideOffset (boltzTilt M (zero_lt_one.trans_le big)) L (2*N+w) (2*K+v)|)):
    let q:=boltzTilt M (zero_lt_one.trans_le big)
    (M*sqrt M)^2*((tailPairLaw q L (2*N+w)).prod (tailPairLaw q L (2*K+v))).real (late5Event n L (earlyFive lp x y))
    ≤(reserveConstant C/(h*sqrt h))*(reserveConstant D/(h*sqrt h))*(8*exp (B*macroVarianceCap a*a^2/8-a*R/2)):=by
  intro q
  exact scaled_two_atom_bill _ _ (zero_lt_one.trans_le big) hp hp C D N K hn hk (by positivity)
    (exact_pinned_tolerance_tail big ap C D L N K w v n lp Np Kp cut eN eK w1 w2 x y low)
#print axioms normalized_true_tolerance_tail
end KiwiLean.R007.BlockFourier.MacroBridge

