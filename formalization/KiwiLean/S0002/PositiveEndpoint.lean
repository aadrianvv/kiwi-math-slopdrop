import KiwiLean.S0002.AbsorbJetErrors
import KiwiLean.S0002.ActualBootstrap
import KiwiLean.S0002.SelectedFrameJets

/-! Final positive-endpoint assembly: the variational bound proved by the
exact Laurent certificate is applied to the actual normal projection of
the arbitrary competing curve. No minimum or smooth geodesic is assumed. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Set Spectral Pullback MeasureTheory Jacobi Filter
open scoped InnerProductSpace Interval Topology

/-- Uniformly for every unrestricted constant-round-speed antipodal loop.
The gain π/12 is deliberately conservative; the certified liminf is π/6. -/
theorem actual_positive_endpoint : ∀ᶠ ε : ℝ in 𝓝 0,ε≠0 →∀c : RoundSpeedLoop E,
    period+(π/12)*ε^2≤ inducedLength fEuclidean ε c := by
  have h := fEuclidean_smooth 3
  obtain ⟨K,k0,rough⟩ := competitive_round_excess fEuclidean h
  obtain ⟨A,B,C,a0,b0,c0,sel⟩ := selected_frame_jets
  obtain ⟨D,d0,tay⟩ := inducedLength_taylor fEuclidean h
  let M := 2*period*D+A*K+B*sqrt K+(C+period)*K^2
  have con : Continuous (fun ε : ℝ ↦ M*|ε|) := continuous_const.mul continuous_abs
  have lt0 : ∀ᶠ ε : ℝ in 𝓝 0, M*|ε|<π/12 := con.continuousAt (Iio_mem_nhds (show M*|(0:ℝ)| < π/12 by simpa using div_pos pi_pos (by norm_num : (0:ℝ)<12)))
  have small : ∀ᶠ ε : ℝ in 𝓝 0,M*|ε|≤π/12 := lt0.mono fun _ z ↦ z.le
  have lt1 : ∀ᶠ ε : ℝ in 𝓝 0,|ε|<1 := continuous_abs.continuousAt (Iio_mem_nhds (show |(0:ℝ)|<1 by norm_num))
  have one : ∀ᶠ ε : ℝ in 𝓝 0,|ε|≤1 := lt1.mono fun _ z ↦ z.le
  have far : π/12≤1 := by linarith [Real.pi_le_four]
  filter_upwards [rough,small,one,close_competitors fEuclidean (fEuclidean_smooth 1)] with ε rough cut small cl
  intro nz c
  by_cases low : inducedLength fEuclidean ε c≤period+ε^2
  · obtain ⟨two,near⟩ := cl c low
    obtain ⟨T,F,S,R⟩ := sel c two near
    obtain ⟨_,_,ac⟩ := T.coords_ac c
    obtain ⟨_,_,l2⟩ := T.coords_deriv_L2 c
    have G := T.signed_normal_lower nz c.curve c.anti ac l2
    rw [T.physical_action_split c] at G
    have tech := tay ε small c
    have Te : |inducedLength fEuclidean ε c-(period*c.speed+ε*firstAverage c+ε^2*secondAverage c)|≤c.speed*period*D*|ε|^3 := by
      have eq : period*c.speed+ε*firstAverage c+ε^2*secondAverage c=c.speed*(period+ε*(∫ t in (0:ℝ)..period,jet₁ fEuclidean (unitPair c t))+ε^2*(∫ t in (0:ℝ)..period,jet₂ fEuclidean (unitPair c t))) := by
        unfold firstAverage secondAverage;ring
      rw [eq];exact tech
    have Z := absorb_errors (round_speed_ge_one c) two rfl small k0 a0 b0 c0 d0 (rough c low) Te F S R
      (by linarith only [G])
    have M0 : M*|ε|^3≤(π/12)*ε^2 := by
      rw [pow_succ,sq_abs];nlinarith only [mul_le_mul_of_nonneg_right cut (sq_nonneg ε)]
    change period+ε^2*(π/6)-M*|ε|^3≤_ at Z
    nlinarith only [Z,M0]
  · have f := mul_le_mul_of_nonneg_right far (sq_nonneg ε)
    linarith only [f,lt_of_not_ge low]

#print axioms actual_positive_endpoint
end
end KiwiLean.S0002.PhysicalFourier
