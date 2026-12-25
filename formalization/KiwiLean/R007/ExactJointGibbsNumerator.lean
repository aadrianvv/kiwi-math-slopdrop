import KiwiLean.R007.AllPairedCharge
import KiwiLean.R007.DurfeeWeightedMixture
/-! Unfold the genuine simultaneous equal-size ordered numerator as a
mixture over BOTH true Durfee coordinates.  Each side mass is normalized
separately, and the original two exact masses and all dominance tests
are kept together inside each conditional price. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set SideCLT
open scoped ENNReal

theorem pair_gibbs_numerator (q:Tilt)(n:ℕ):
    ((boltzLaw q).prod (boltzLaw q)).real (pairAtSize n)=
    ∑'d:ℕ,(sideLaw q).real {d}*(∑'e:ℕ,(sideLaw q).real {e}*(sidePairPrice q d e n).toReal):=by
  let w:=fun d:ℕ=>(sideLaw q).real {d}
  let P:=fun d e:ℕ=>(sidePairPrice q d e n).toReal
  let A:=fun j:ℕ×ℕ=>w j.1*w j.2*P j.1 j.2
  have W:Summable w:=by
    simp only [w,sideLaw_atom];exact (sideWeight_summable q).div_const _
  have P1(d e:ℕ):P d e≤1:=by
    change ((pairLaw q d).prod (pairLaw q e)).real _≤1;exact measureReal_le_one
  have S:Summable A:=Summable.of_nonneg_of_le
    (fun j=>mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) ENNReal.toReal_nonneg)
    (fun j=>mul_le_of_le_one_right (mul_nonneg measureReal_nonneg measureReal_nonneg) (P1 j.1 j.2))
    (W.mul_of_nonneg W (fun _=>measureReal_nonneg) (fun _=>measureReal_nonneg))
  have T(j:ℕ×ℕ):ENNReal.ofReal (sideWeight q j.1)*(ENNReal.ofReal (sideWeight q j.2)*sidePairPrice q j.1 j.2 n)≠⊤:=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
  have raw:((boltzLaw q).prod (boltzLaw q)).real (pairAtSize n)=∑'j,A j:=by
    rw [measureReal_def,mixed_pair_law,ENNReal.toReal_mul,ENNReal.toReal_mul,
        ENNReal.tsum_toReal_eq T,
        ←tsum_mul_left,←tsum_mul_left]
    apply tsum_congr;intro j
    simp only [A,w,P,ENNReal.toReal_mul,ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (KiwiLean.R007.normalizer_pos _).le,
      ENNReal.toReal_ofReal (sideWeight_pos _ _).le,sideLaw_atom]
    ring
  rw [raw,S.tsum_prod]
  apply tsum_congr;intro i
  rw [←tsum_mul_left]
  apply tsum_congr;intro j
  change w i*w j*P i j=w i*(w j*P i j)
  ring

#print axioms pair_gibbs_numerator
end KiwiLean.R007.BlockFourier
