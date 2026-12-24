import KiwiLean.S0002.UniformBlendCore
namespace KiwiLean.S0002.PhysicalFourier
open Real Set Metric NormedSpace NegativeTrial Filter
open _root_.KiwiLean.S0002.Pullback
open scoped ContDiff Topology
noncomputable section
/-- For every tolerance, the entire interpolation is uniformly as close to
the round norm as desired for a whole neighbourhood of zero. -/
theorem uniform_near_round (η : ℝ) (hη : 0<η) : ∀ᶠ ε : ℝ in 𝓝 0,∀ s∈Icc (0:ℝ) 1,∀ x : E,
    (1-η)*‖x‖≤Pullback.gauge (interpolant s) ε x ∧ Pullback.gauge (interpolant s) ε x≤(1+η)*‖x‖ := by
  obtain ⟨M,hM,H⟩:=blend_uniform_comparison
  have ln : Continuous (fun ε : ℝ => Real.exp (-(M*|ε|))) := Real.continuous_exp.comp ((continuous_const.mul continuous_abs).neg)
  have un : Continuous (fun ε : ℝ => Real.exp (M*|ε|)) := Real.continuous_exp.comp (continuous_const.mul continuous_abs)
  let L : Set ℝ := {ε | 1-η<Real.exp (-(M*|ε|))}
  let U : Set ℝ := {ε | Real.exp (M*|ε|)<1+η}
  have lo : IsOpen L := isOpen_lt continuous_const ln
  have uo : IsOpen U := isOpen_lt un continuous_const
  have l0 : (0:ℝ)∈L := by dsimp [L];simpa using sub_lt_self 1 hη
  have u0 : (0:ℝ)∈U := by dsimp [U];simpa using lt_add_of_pos_right 1 hη
  filter_upwards [lo.mem_nhds l0,uo.mem_nhds u0] with ε hl hu
  intro s hs x
  exact ⟨(mul_le_mul_of_nonneg_right (show 1-η≤Real.exp (-(M*|ε|)) from hl.le) (norm_nonneg x)).trans (H s hs ε x).1,
    (H s hs ε x).2.trans (mul_le_mul_of_nonneg_right (show Real.exp (M*|ε|)≤1+η from hu.le) (norm_nonneg x))⟩


#print axioms uniform_near_round
end
end KiwiLean.S0002.PhysicalFourier
