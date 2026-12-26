import KiwiLean.R033.BrownianWindow
import KiwiLean.R033.DyadicUtilities
/-! Actual Brownian realizations of the dyadic path-law chain. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

def liteHeight (F:FBM (1/2)) (q:ℝ) (w:F.Ω):ℝ:=‖F.block q w‖/sqrt q
theorem liteHeightNonneg (F:FBM (1/2)) (q:ℝ) (w:F.Ω):0≤liteHeight F q w:=
  div_nonneg (norm_nonneg _) (sqrt_nonneg _)
theorem liteBrownianProfile (F:FBM (1/2)) {q:ℝ} (pos:0<q) (t:ℝ) (w:F.Ω):
    |brownianPulse F (show q≤q+q by linarith) t w|≤sqrt 2*liteHeight F q w*blockProfile (log q) t:=by
  have B:=brownianPulse_bound F (a:=q) (b:=q+q) (by linarith) t w
  have H:=normalized_pulse_bound pos t
  have G:=mul_le_mul_of_nonneg_right H (liteHeightNonneg F q w)
  have E: sqrt q * liteHeight F q w=‖F.block q w‖:=by unfold liteHeight;field_simp
  calc _ ≤ pulse t q*‖F.block (q+q-q) w‖:=B
       _ = pulse t q*‖F.block q w‖:=congrArg (fun r:ℝ=>pulse t q*‖F.block r w‖) (by ring)
       _ = (pulse t q*sqrt q)*liteHeight F q w:=by rw [mul_assoc,E]
       _ ≤ _ :=by simpa only [mul_right_comm _ (blockProfile _ _)] using G

def liteStart (q:ℝ)(i:ℕ):ℝ:=q*(2:ℝ)^i
theorem litePos {q:ℝ}(pos:0<q)(i:ℕ):0<liteStart q i:=mul_pos pos (pow_pos (by norm_num) _)
theorem liteNext (q:ℝ)(i:ℕ):liteStart q (i+1)=liteStart q i+liteStart q i:=by unfold liteStart;rw [pow_succ];ring
def liteNoise (F:FBM.{0} (1/2)) {q:ℝ} (pos:0<q) (i:ℕ):PathLaw (windowKernel (liteStart q i) (liteStart q (i+1))):=
  brownianWindow F (litePos pos i) (by rw [liteNext];linarith only [litePos pos i])
def liteWeightedHeight (F:FBM.{0} (1/2)) {q:ℝ} (i:ℕ) (u:F.Ω):ℝ:=sqrt 2 * liteHeight F (liteStart q i) u

theorem liteFieldProfile (F:FBM.{0} (1/2)) {q:ℝ} (pos:0<q) (i:ℕ)(u:F.Ω)(t:ℝ):
    |(liteNoise F pos i).X t u|≤liteWeightedHeight (q:=q) F i u*exp (-(1/2:ℝ)*|t-log (liteStart q i)|):=by
  change |brownianPulse F (a:=liteStart q i) (b:=liteStart q (i+1)) _ t u|≤_
  simp only [liteNext]
  exact (liteBrownianProfile F (litePos pos i) t u).trans
    (mul_le_mul_of_nonneg_left (profile_half _ _) (mul_nonneg (sqrt_nonneg _) (liteHeightNonneg _ _ _)))

def liteChainRead (F:FBM.{0} (1/2)) {q:ℝ}(pos:0<q)(n:ℕ){b:ℝ}(R:PathLaw (windowKernel (liteStart q n) b))
    (v:Fin n→F.Ω)(w:R.Ω)(t:ℝ):ℝ:=(∑i:Fin n,(liteNoise F pos i).X t (v i))+R.X t w

#print axioms liteFieldProfile
end KiwiLean.R033
