import KiwiLean.R398.CardyGridAffine
import KiwiLean.R398.CardyGridLines

/-!
# Measurable piecewise constant anti-slope

Off the open interpolation cells the density is defined to be zero.
At every non-lattice point only a single line can be exceptional in
a sufficiently small disk. Thus the literal finite hat interpolation
satisfies the geometric hypothesis of the Cauchy correction.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

variable {V : Set Site} {D : Pointed V} {ξ : ℝ} {w : ℂ} {f : Face}

theorem close_inside (q : Budget ξ (radius V)) (hz : w ∈ zone D ξ) {p : Site}
    (near : dist (center p) w ≤ physical ξ (radius V)) : p ∈ V := by
  by_contra outside
  apply tile_outside outside (center_tile p) (clearance_ball V w _)
  rw [mem_ball]
  linarith only [zone_lower D q hz,q.depth_pos,near]

theorem Face.internal (q : Budget ξ (radius V)) (hz : w ∈ zone D ξ)
    (h : f.Closed w) : f.Internal V := by
  have cmp := f.close h
  rw [dist_comm] at cmp
  refine ⟨close_inside q hz (by linarith only [cmp,q.sample_small,q.sample_large]),
    close_inside q hz ?_,close_inside q hz ?_⟩
  · have near := dist_triangle (center f.eastEnd) (center f.p) w
    rw [unit_distance (adjacent_symm f.adj₁)] at near
    linarith only [cmp,near,q.sample_small,q.sample_large]
  · have near := dist_triangle (center f.northEnd) (center f.p) w
    rw [unit_distance (adjacent_symm f.adj₂)] at near
    linarith only [cmp,near,q.sample_small,q.sample_large]

def live (D : Pointed V) (ξ : ℝ) : Set ℂ := zone D ξ ∩ {z | ∃ f : Face, f.Strict z}

theorem live_open (D : Pointed V) (ξ : ℝ) : IsOpen (live D ξ) := by
  apply IsOpen.inter (core_open D.toDiskMap _)
  exact isOpen_iff_mem_nhds.mpr fun _ h => by
    obtain ⟨f,hf⟩ := h
    exact mem_of_superset (f.strict_open.mem_nhds hf) (fun _ hw => ⟨f,hw⟩)

def raw (dom : Domain V) (P : Site → ℂ) (z : ℂ) :=
  antiSlope (fderiv ℝ (interp dom P) z)

def density (D : Pointed V) (ξ : ℝ) (dom : Domain V) (P : Site → ℂ) : ℂ → ℂ :=
  (live D ξ).indicator (raw dom P)

theorem density_off (dom : Domain V) (P : Site → ℂ) (h : w ∉ zone D ξ) :
    density D ξ dom P w = 0 := indicator_of_notMem (fun a => h a.1) _

theorem raw_constant (dom : Domain V) (P : Site → ℂ) (inside : f.Internal V)
    (h : f.Strict w) : raw dom P w = antiSlope (f.gradient P) := by
  rw [raw,(Face.derivative dom P inside h).fderiv]

theorem density_at (dom : Domain V) (P : Site → ℂ) (q : Budget ξ (radius V))
    (hz : w ∈ zone D ξ) (h : f.Strict w) :
    density D ξ dom P w = antiSlope (f.gradient P) := by
  rw [density,indicator_of_mem (show w ∈ live D ξ from ⟨hz,f,h⟩),
    raw_constant dom P (Face.internal q hz h.closed) h]

theorem density_measurable (D : Pointed V) (dom : Domain V) (P : Site → ℂ)
    (q : Budget ξ (radius V)) : Measurable (density D ξ dom P) := by
  classical
  have cont : ContinuousOn (raw dom P) (live D ξ) := by
    rintro z ⟨hz,f,h⟩
    have eq : raw dom P =ᶠ[𝓝 z] fun _ => antiSlope (f.gradient P) := by
      filter_upwards [f.strict_open.mem_nhds h] with w hw
      exact raw_constant dom P (Face.internal q hz h.closed) hw
    exact (continuousAt_const.congr_of_eventuallyEq eq).continuousWithinAt
  exact cont.measurable_piecewise (g := fun _ => (0:ℂ)) continuousOn_const
    (live_open D ξ).measurableSet

theorem local_cells (D : Pointed V) (dom : Domain V) (P : Site → ℂ) (q : Budget ξ (radius V)) :
    LocalAffineCells (zone D ξ) (Set.range center) (interp dom P) (density D ξ dom P) := by
  rintro z ⟨hz,off⟩
  obtain ⟨v,vn,near⟩ := lines off
  have op : IsOpen (zone D ξ) := core_open _ _
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (op.mem_nhds hz) (show {w | ((w-z)/v).im ≠ 0 → offGrid w} ∈ 𝓝 z from near))
  refine ⟨v,r,vn,rp,fun _ h => (sub h).1,?_⟩
  intro w hw wn
  have h := (sub hw).1
  obtain ⟨f,t⟩ := strict_cover ((sub hw).2 wn)
  obtain ⟨s,sp,room⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (op.mem_nhds h) (f.strict_open.mem_nhds t))
  refine ⟨f.gradient P,s,sp,Face.derivative dom P (Face.internal q h t.closed) t,
    (density_at dom P q h t).symm,?_⟩
  intro x hx
  exact (density_at dom P q (room hx).1 (room hx).2).trans (density_at dom P q h t).symm

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid
