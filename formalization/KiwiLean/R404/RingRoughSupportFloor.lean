import KiwiLean.R404.RingRoughExperiment
import KiwiLean.R404.RingAngularWitness

/-! The exact ring probes have a positive support coefficient at every
fixed angular tolerance. A nontrivial comparison needs only marked
objects whose four consecutive gaps exceed a uniform threshold. -/

noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Set Filter MeasureTheory Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open GPSPlane.Cutoff.Moment
open scoped Topology

theorem ring_nonneg {ρ δ η N : ℝ} (np : 0 < N) {Q : Quad} (marked : MarkedQuad Q) :
    0 ≤ ringExperiment ρ δ η N Q := by
  have rp := radius_pos marked
  exact mul_nonneg (div_nonneg (Bridge.mass_nn _) (Bridge.mass_nn _))
    (Real.rpow_nonneg (div_pos rp np).le _)

theorem ring_support_floor (charts : DomainCharts) {ρ τ : ℝ}
    (rp : 0 < ρ) (rs : ρ ≤ 1/10000) (tp : 0 < τ) :
    ∃ l : ℝ, 0 < l ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ N : ℝ in atTop,
      Supports N (2*τ) l (ringExperiment ρ δ η N) := by
  obtain ⟨d,dp,order⟩ := disk_order charts
  obtain ⟨U,up,high⟩ := (order.dilate rp).upper
  obtain ⟨K,kp,base⟩ := support_base charts (show 0 < τ/4 by positivity)
  refine ⟨K/U,div_pos kp up,?_⟩
  filter_upwards [ring_accurate charts dp order rp rs (K*τ) (mul_pos kp tp)] with δ first
  filter_upwards [first] with η test
  filter_upwards [test,base,high,eventually_gt_atTop (0:ℝ)] with N pay lower hi np
  intro Q win
  have upper : diskMass ρ N ≤ U := hi.le
  have cmp := mul_le_mul_of_nonneg_right upper
    (ring_nonneg (ρ:=ρ) (δ:=δ) (η:=η) np win.1)
  rw [div_mul_eq_mul_div,div_le_iff₀ up]
  linarith only [lower Q win,(abs_le.mp (pay Q win)).1,cmp]

theorem active_ring_gaps {Q : Quad} {τ : ℝ} (tp : 0 < τ)
    (marked : MarkedQuad Q) (active : τ ≤ mass 1 Q.offsets) :
    τ^3 ≤ Q.offsets 0 ∧ τ^3 ≤ Q.offsets 1-Q.offsets 0 ∧
    τ^3 ≤ Q.offsets 2-Q.offsets 1 ∧ τ^3 ≤ 2*π-Q.offsets 2 := by
  have wide := mass_wide (L:=1/τ^3) marked
    (by rw [one_div_one_div]; exact pow_le_pow_left₀ tp.le active 3)
  obtain ⟨tip,first,last,_⟩ := wide
  simp only [one_div_one_div,distEnd,le_min_iff] at tip first last
  exact ⟨(tip 0).1,first.1,last.1,(tip 2).2⟩

#print axioms ring_support_floor
#print axioms active_ring_gaps
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
