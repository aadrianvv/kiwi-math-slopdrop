import KiwiLean.R404.RingRoughAtlasTransfer

/-! # Angular transfer from a countable family of axial paths

The chart replicas and their physical collar determine a finite net.
The square scale can then be made small enough to clear the entire
net before choosing the inner annulus radius. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter MeasureTheory Metric Rim RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom PivotalAngle.Amplitude
open scoped Topology Classical

theorem stable_of_axial_paths {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (charts : DomainCharts) (read : FlatAngularReads μ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/10000 ∧ Stable (ringExperiment ρ) := by
  obtain ⟨A,ac,outer⟩ := regular_surface (read.prices charts)
  choose! E ec reg using outer
  obtain ⟨ρ,rp,small,_,good,inner⟩ := calibrated_ring_radii
    (fun _ : Fin 0 => 0) (fun x => Fin.elim0 x) (show (0:ℝ) < 1/10000 by norm_num)
    zero_lt_one A ac E ec
  have rs : ρ ≤ 1/10000 := by linarith
  refine ⟨ρ,rp,rs,stable_of_positive_rings charts rp rs ?_⟩
  refine (physical_replication charts).mono ?_
  intro τ build ε ep
  obtain ⟨α,ap,geo⟩ := build (ε/2) (half_pos ep)
  refine ⟨α,ap,?_⟩
  intro d w dp dw sm
  obtain ⟨B,h,hp,select⟩ := geo d w dp dw sm
  have large := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop B)
  have fine := panel_step_small.eventually
    ((eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds)
  obtain ⟨n,big,low⟩ := (large.and fine).exists
  intro bad
  obtain ⟨i,fail,clear⟩ := ((panel_step_small.eventually bad).and (atlas_clear n)).exists
  apply fail
  refine inner.mono ?_
  rintro η ⟨ip,thin,out⟩
  have wide : 4*η < ρ := by linarith only [thin]
  have move := atlas_transfer charts read ip wide (reg ρ good η out ip wide) clear big low.le
    (show 0 < ε/2/2^(5/4:ℝ) by positivity)
  filter_upwards [select,move,eventually_gt_atTop (0:ℝ)] with N go price np
  intro Q win active
  filter_upwards [go Q win active,price,eventually_gt_atTop (0:ℝ)] with M replica pay mp
  obtain ⟨P,winP,angles,V,U,dom,rng,D,E,z,t,rfl,rfl,sc,bc,bd,far,here⟩ := replica
  refine ⟨_,winP,angles,V,U,dom,rng,D,E,z,t,rfl,rfl,?_⟩
  simp only [deep_price_panel]
  constructor
  · rw [abs_sub_comm] at sc
    exact panel_scale mp winP.2.1 winP.2.2 (panel_price_bounds ..) ep sc
      ((pay _ _).1 bc far)
  exact panel_scale np win.2.1 win.2.2 (panel_price_bounds ..) ep sc
    ((pay _ _).2 bd here)

theorem sharp_of_axial_paths {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (charts : DomainCharts) (read : FlatAngularReads μ) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c := by
  obtain ⟨ρ,rp,rs,stable⟩ := stable_of_axial_paths charts read
  exact sharp_of_rings charts rp rs stable

#print axioms stable_of_axial_paths
#print axioms sharp_of_axial_paths
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
