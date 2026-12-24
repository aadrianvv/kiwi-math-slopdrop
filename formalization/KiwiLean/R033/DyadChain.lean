import KiwiLean.R033.BrownianWindow
import KiwiLean.R033.BrownianHeight
import KiwiLean.R033.DyadicUtilities
/-! Actual Brownian realizations of the dyadic path-law chain. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

def dyadStart (q:ℝ)(i:ℕ):ℝ:=q*(2:ℝ)^i
theorem dyad_pos {q:ℝ}(pos:0<q)(i:ℕ):0<dyadStart q i:=mul_pos pos (pow_pos (by norm_num) _)
theorem dyad_next (q:ℝ)(i:ℕ):dyadStart q (i+1)=dyadStart q i+dyadStart q i:=by unfold dyadStart;rw [pow_succ];ring
def dyadNoise (F:FBM.{0} (1/2)) {q:ℝ} (pos:0<q) (i:ℕ):PathLaw (windowKernel (dyadStart q i) (dyadStart q (i+1))):=
  brownianWindow F (dyad_pos pos i) (by rw [dyad_next];linarith only [dyad_pos pos i])
def weightedHeight (F:FBM.{0} (1/2)) {q:ℝ} (i:ℕ) (u:F.Ω):ℝ:=sqrt 2 * blockHeight F (dyadStart q i) u

theorem dyad_field_profile (F:FBM.{0} (1/2)) {q:ℝ} (pos:0<q) (i:ℕ)(u:F.Ω)(t:ℝ):
    |(dyadNoise F pos i).X t u|≤weightedHeight (q:=q) F i u*exp (-(1/2:ℝ)*|t-log (dyadStart q i)|):=by
  change |brownianPulse F (a:=dyadStart q i) (b:=dyadStart q (i+1)) _ t u|≤_
  simp only [dyad_next]
  exact (brownian_dyadic_profile F (dyad_pos pos i) t u).trans
    (mul_le_mul_of_nonneg_left (profile_half _ _) (mul_nonneg (sqrt_nonneg _) (blockHeight_nonneg _ _ _)))

def chainRead (F:FBM.{0} (1/2)) {q:ℝ}(pos:0<q)(n:ℕ){b:ℝ}(R:PathLaw (windowKernel (dyadStart q n) b))
    (v:Fin n→F.Ω)(w:R.Ω)(t:ℝ):ℝ:=(∑i:Fin n,(dyadNoise F pos i).X t (v i))+R.X t w

#print axioms dyad_field_profile
end KiwiLean.R033
