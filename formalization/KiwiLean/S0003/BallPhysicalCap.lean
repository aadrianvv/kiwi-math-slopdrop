import KiwiLean.S0003.BallTwoCap
import KiwiLean.S0003.BallSimilarity
/-! Genuine physical two-ball gain at every Brownian target radius and
separation. Both balls may be translated. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
open scoped ContDiff
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] [Nontrivial H] in
theorem physical_two_ball_image (a:H) (e:H) {ρ s:ℝ} (rp:0<ρ):
    MapsTo (fun z:H=>a+ρ • z) (closedBall (0:H) 1 ∪ closedBall ((s/ρ) • e) 1)
      (closedBall a ρ ∪ closedBall (a+s • e) ρ) := by
  intro z hz
  have eq:ρ*(s/ρ)=s:=by field_simp
  rcases hz with h|h
  · left
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos rp]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show ‖z‖≤1 by simpa only [Metric.mem_closedBall,dist_zero_right] using h) rp.le
  · right
    have d:a+ρ • z-(a+s • e)=ρ • (z-(s/ρ) • e):=by rw [smul_sub,smul_smul,eq]; abel
    rw [Metric.mem_closedBall,dist_eq_norm,d,norm_smul,Real.norm_eq_abs,abs_of_pos rp]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show ‖z-(s/ρ) • e‖≤1 by simpa only [Metric.mem_closedBall,dist_eq_norm] using h) rp.le

theorem physical_two_ball_capacity (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β)
    (dim:Module.finrank ℝ H=β+2) (a:H) (e:sphere (0:H) 1) {ρ s:ℝ} (rp:0<ρ) (sp:0≤s) :
    ρ^β * ((β:ℝ)*μ.toSphere.real univ/2) * (1+twoBallGain (Module.finrank ℝ H)*min (s/ρ) 1) ≤
      smoothCapacity μ (closedBall a ρ ∪ closedBall (a+s • (e:H)) ρ) := by
  let A:=closedBall a ρ ∪ closedBall (a+s • (e:H)) ρ
  have ne:(smoothEnergySet μ A).Nonempty:=by
    apply actual_bump_cost μ (R:=ρ+‖a‖+‖a+s • (e:H)‖) (by positivity)
    intro x h
    change x∈closedBall a ρ ∨ x∈closedBall (a+s • (e:H)) ρ at h
    change dist x 0≤_
    rcases h with left|right
    · have tr:=dist_triangle x a 0
      rw [dist_zero_right a] at tr
      linarith only [tr,Metric.mem_closedBall.mp left,norm_nonneg (a+s • (e:H))]
    · have tr:=dist_triangle x (a+s • (e:H)) 0
      rw [dist_zero_right (a+s • (e:H))] at tr
      linarith only [tr,Metric.mem_closedBall.mp right,norm_nonneg a]
  apply le_csInf ne
  rintro u ⟨F,sm,comp,dom,rfl⟩
  have h:=two_ball_test_energy μ β bp dim (pullToUnit F a ρ) (pullToUnit_smooth F sm a ρ)
    (pullToUnit_compact F comp a rp) e (div_nonneg sp rp.le)
    (fun z hz=>dom _ (physical_two_ball_image a (e:H) rp hz))
  have g:=physical_energy_rescale μ β dim F (sm.differentiable (by simp)) a rp
  rw [g]
  nlinarith only [mul_le_mul_of_nonneg_left h (pow_nonneg rp.le β)]

#print axioms physical_two_ball_image
#print axioms physical_two_ball_capacity
end KiwiLean.S0003
