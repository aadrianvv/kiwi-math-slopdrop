import KiwiLean.R033.DoubleWindow

/-! Reflection of the auxiliary stationary process for pricing both
sides of the joined time interval. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def reflectStationary (G : PathLaw stationary) : PathLaw stationary where
  Ω := G.Ω
  μ := G.μ
  X := fun t w => G.X (-t) w
  meas := fun _ => G.meas _
  cont := fun w => (G.cont w).comp continuous_neg
  gaussian := G.gaussian.comp_right (fun t => -t)
  mean := fun _ => G.mean _
  covar := fun s t => by
    rw [G.covar]
    unfold stationary
    rw [show (-s - -t)/2 = -((s-t)/2) by ring,cosh_neg]

theorem exteriorEnvelope_abs (G : PathLaw stationary) {w : G.Ω} {D : ℝ}
    (hw : w ∈ exteriorEnvelope G D) (t : ℝ) (ht : t ≤ 0) :
    |G.X t w| ≤ D * exp (-t/2) := by
  have H := hw.1 t ht
  have L := hw.2 t ht
  simp only [one_mul,neg_mul,ouGain,sub_zero] at H L
  rw [mul_comm]
  exact abs_le.mpr ⟨neg_le.mp L,H⟩

#print axioms reflectStationary
end KiwiLean.R033
