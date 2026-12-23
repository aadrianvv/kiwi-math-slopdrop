import KiwiLean.S0002.PhysicalVariation
import KiwiLean.S0002.RadialJet
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! No change of metric or normal data is hidden at the boundary between the
finite Fourier calculation and the actual Euclidean sphere.  The *integral*
of the genuine second speed coefficient at a great circle is exactly Q. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real MeasureTheory Perturbation Pullback
open scoped Interval
abbrev E := EuclideanSpace ℝ (Fin 3)
def xyz : E ≃L[ℝ] Vec := PiLp.continuousLinearEquiv 2 ℝ _
def fEuclidean (x : E) := perturbation (xyz x)
theorem fEuclidean_smooth (k : WithTop ℕ∞) : ContDiff ℝ k fEuclidean :=
  (smooth_perturbation k).comp xyz.contDiff
theorem fEuclidean_derivative (x n : E) :
    (fderiv ℝ fEuclidean x) n=aIn (1/2) (1/1000) (xyz x) (xyz n) := by
  have P := ((smooth_perturbation 1).differentiable (by simp) (xyz x)).hasFDerivAt.comp x xyz.hasFDerivAt
  exact (congrArg (fun L : E→L[ℝ] ℝ ↦ L n) P.fderiv).trans (actual_normal _ _)

def orbitPoint (e g : E) (t : ℝ) : E := cos t • e+sin t • g
def orbitVelocity (e g : E) (t : ℝ) : E := (-sin t) • e+cos t • g
@[simp] theorem shift_point (e g : E) (t : ℝ) : orbitPoint e g (t+π/2)=orbitVelocity e g t := by
  simp [orbitPoint,orbitVelocity,cos_add,sin_add]
theorem deriv_point (e g : E) (t : ℝ) :
    HasDerivAt (orbitPoint e g) (orbitVelocity e g t) t :=
  ((hasDerivAt_cos t).smul_const e).add ((hasDerivAt_sin t).smul_const g)
theorem deriv_velocity (e g : E) (t : ℝ) :
    HasDerivAt (orbitVelocity e g) (-orbitPoint e g t) t := by
  simpa [orbitPoint,orbitVelocity,neg_smul] using
    (((hasDerivAt_sin t).neg).smul_const e).add ((hasDerivAt_cos t).smul_const g)
theorem actualF_point (e g : E) (t : ℝ) :
    physicalF (xyz e) (xyz g) t=fEuclidean (orbitPoint e g t) := by
  unfold physicalF fEuclidean;congr 1;ext i;change _=cos t*e i+sin t*g i;unfold circle;ring
theorem actualA_point (e g n : E) (t : ℝ) :
    physicalA (xyz e) (xyz g) (xyz n) t=fderiv ℝ fEuclidean (orbitPoint e g t) n := by
  rw [physicalA,actual_normal,fEuclidean_derivative]
  congr 1;ext i;change _=cos t*e i+sin t*g i;unfold circle;ring

theorem physical_circle_second (e g : E) :
    (∫ t in (0:ℝ)..Spectral.period, twiceSecond fEuclidean (orbitPoint e g t) (orbitVelocity e g t)
      ((fderiv ℝ fEuclidean (orbitPoint e g t)) (orbitVelocity e g t)))/2
      = Q (physicalF (xyz e) (xyz g)) := by
  let F := physicalF (xyz e) (xyz g)
  let R (t : ℝ) := F (t+π/2)
  have f : F=fEuclidean ∘ orbitPoint e g := funext (actualF_point e g)
  have r : R=fEuclidean ∘ orbitVelocity e g := funext fun t ↦ by
    dsimp [R];rw [f];simp
  have sm := (fEuclidean_smooth 2).differentiable (by decide)
  have dF (t) : deriv F t=fderiv ℝ fEuclidean (orbitPoint e g t) (orbitVelocity e g t) := by
    rw [f];exact ((sm _).hasFDerivAt.comp_hasDerivAt t (deriv_point e g t)).deriv
  have dR (t) : deriv R t= -(fderiv ℝ fEuclidean (orbitVelocity e g t) (orbitPoint e g t)) := by
    rw [r,((sm _).hasFDerivAt.comp_hasDerivAt t (deriv_velocity e g t)).deriv,map_neg]
  have F2 : ContDiff ℝ 2 F := by rw [f];apply (fEuclidean_smooth _).comp;unfold orbitPoint;fun_prop
  have R2 : ContDiff ℝ 2 R := by rw [r];apply (fEuclidean_smooth _).comp;unfold orbitVelocity;fun_prop
  have A := F2.continuous.sub R2.continuous
  have B := (F2.continuous_deriv (by decide))
  have C := (R2.continuous_deriv (by decide))
  have eq (t) : twiceSecond fEuclidean (orbitPoint e g t) (orbitVelocity e g t)
      ((fderiv ℝ fEuclidean (orbitPoint e g t)) (orbitVelocity e g t)) =
      (F t-R t)*(F t-R t)+deriv F t*deriv F t+2*(deriv F t*deriv R t) := by
    rw [twiceSecond,dF,dR,f,r];dsimp;ring
  simp_rw [eq]
  rw [intervalIntegral.integral_add ((A.mul A).add (B.mul B)).intervalIntegrable
      ((B.mul C).const_mul 2).intervalIntegrable,
    intervalIntegral.integral_add (A.mul A).intervalIntegrable (B.mul B).intervalIntegrable,
    intervalIntegral.integral_const_mul]
  change _ = _/2+_/2+_
  dsimp only [R,F];ring

#print axioms fEuclidean_derivative
#print axioms physical_circle_second
end
end KiwiLean.S0002.PhysicalFourier
