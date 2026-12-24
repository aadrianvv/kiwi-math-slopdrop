import KiwiLean.R404.AmplitudeApprox

/-! # The single-site prefactor from positive-radius comparison tests -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem Representative.sharp {E : ℕ → Quad → Set Config} (H : Representative E)
     (charts : DomainCharts) {ρ : ℝ} (pos : 0 < ρ)
    (small : ρ ≤ 1/10000) (input : Stable (experiment E ρ)) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c := by
  obtain ⟨d,dp,order⟩ := disk_order charts
  have scaled := order.dilate pos
  obtain ⟨U,_,hi⟩ := scaled.upper
  have p : 0 < d/ρ^(5/4:ℝ) := by positivity
  obtain ⟨a,ap,tend⟩ := limit charts (half_pos p)
    ((scaled.lower _ (half_lt_self p)).mono fun _ h => h.le)
    (hi.mono fun _ h => h.le) (H.accurate charts dp order pos small) input
  have lim : Tendsto (fun R : ℝ => R/ρ) atTop atTop :=
    tendsto_id.atTop_div_const pos
  refine ⟨ρ^(5/4:ℝ)*a,by positivity,?_⟩
  apply ((tend.comp lim).const_mul (ρ^(5/4:ℝ))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  dsimp only [Function.comp_apply,diskMass]
  rw [mul_div_cancel₀ _ pos.ne',div_rpow rp.le pos.le]
  field_simp

theorem sharp_of_stable (charts : DomainCharts) {ρ : ℝ} (pos : 0 < ρ)
    (small : ρ ≤ 1/10000) (input : Stable (angularTest ρ)) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c := by
  exact opened_rep.sharp charts pos small input

#print axioms sharp_of_stable
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude

namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set Filter PivotalAngle.Amplitude KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem snapshot_of_angular_tests (charts : DomainCharts) {ρ : ℝ} (pos : 0 < ρ)
    (small : ρ ≤ 1/10000) (angular : Stable (angularTest ρ))
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), OpenDiskTests e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  obtain ⟨c,cp,sharp⟩ := sharp_of_stable charts pos small angular
  exact snapshot_of_open_disks cp sharp charts input

#print axioms snapshot_of_angular_tests
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
