import KiwiLean.S0002.PhysicalVariation
import KiwiLean.S0002.RadialJet
import KiwiLean.S0002.EuclideanOrbit

/-! No change of metric or normal data is hidden at the boundary between the
finite Fourier calculation and the actual Euclidean sphere.  The *integral*
of the genuine second speed coefficient at a great circle is exactly Q. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real MeasureTheory Perturbation Pullback
open scoped Interval
theorem actualF_point (e g : E) (t : ℝ) :
    physicalF (xyz e) (xyz g) t=fEuclidean (orbitPoint e g t) := by
  unfold physicalF fEuclidean;congr 1;ext i;change _=cos t*e i+sin t*g i;unfold circle;change e i*cos t+g i*sin t=cos t*e i+sin t*g i;ring
theorem actualA_point (e g n : E) (t : ℝ) :
    physicalA (xyz e) (xyz g) (xyz n) t=fderiv ℝ fEuclidean (orbitPoint e g t) n := by
  rw [physicalA,actual_normal,fEuclidean_derivative]
  congr 1;ext i;change _=cos t*e i+sin t*g i;unfold circle;change e i*cos t+g i*sin t=cos t*e i+sin t*g i;ring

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
  have ia : IntervalIntegrable (fun t ↦ (F t-R t)*(F t-R t)) volume 0 Spectral.period := (A.mul A).intervalIntegrable _ _
  have ib : IntervalIntegrable (fun t ↦ deriv F t*deriv F t) volume 0 Spectral.period := (B.mul B).intervalIntegrable _ _
  have iab : IntervalIntegrable (fun t ↦ (F t-R t)*(F t-R t)+deriv F t*deriv F t) volume 0 Spectral.period := ia.add ib
  have ic : IntervalIntegrable (fun t ↦ 2*(deriv F t*deriv R t)) volume 0 Spectral.period := ((B.mul C).const_mul 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add iab ic,intervalIntegral.integral_add ia ib,intervalIntegral.integral_const_mul]
  change _ = _/2+_/2+_
  dsimp only [R,F];ring

#print axioms fEuclidean_derivative
#print axioms physical_circle_second
end
end KiwiLean.S0002.PhysicalFourier
