import KiwiLean.R404.RingRoughPaintShell

/-! The integer-mesh rational path criterion for the actual negative
snapshot. The marks, masks, and random exterior are all eliminated
from the input. The only probabilistic prices are finite intersections
of the fixed rational rectangular path tests. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

open Banks

theorem prepared_raster {e : ℝ} (ep : 0 < e) : Prepared cleanSchedule e := by
  obtain ⟨A,ac,clear⟩ := clear_scales ep
  intro Z ct S
  have sm := ct.union (ac.union (forbidden_countable S))
  refine ((frequent_clean sm).and_eventually self_mem_nhdsWithin).mono ?_
  rintro γ ⟨avoid,gp⟩
  have pos : 0 < γ := gp
  have free : γ ∉ forbidden S := fun h => avoid (.inr (.inr h))
  have out : γ ∉ A := fun h => avoid (.inr (.inl h))
  refine ⟨fun h => avoid (.inl h),?_⟩
  intro B k t u tp tu u1
  let T := cleanSchedule S t u tp tu u1
  filter_upwards [clean_marks pos free B k t u tp tu u1,safe_axis pos ep k,
    clear γ out pos k] with y pixels safe good
  intro inj
  obtain ⟨a,ap,ae,away,width⟩ := pick_width pos ep inj
  refine ⟨a,ap,ae,away,?_⟩
  have wall : (wallSet γ B (allPixels T)).Countable :=
    (Finset.finite_toSet _).countable.union (Finset.finite_toSet _).countable
  have count := wall.union (countable_iUnion fun j => shell_countable γ e a (y j))
  have ready := (pixels inj).and
    ((twice.eventually (good a ap ae away)).and
      ((eventually_lt_nhds (half_pos ap)).filter_mono nhdsWithin_le_nhds))
  refine ((frequent_faces γ (coords y) count).and_eventually ready).mono ?_
  rintro δ ⟨⟨dp,ne,off⟩,test,ok,small⟩
  exact ⟨test ne (fun i h => off i (.inl h)),
    shell_ready pos ep ap dp ae small.le safe width ne
      (fun j i h => off i (.inr (mem_iUnion.mpr ⟨j,h⟩))) ok⟩

theorem snapshot_of_fixed_rational_prices (charts : DomainCharts) (read : RationalPrices) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) :=
  snapshot_of_prepared charts read (clean_valid ratios count_ratios)
    ((show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin).mono
      (fun _ ep => prepared_raster ep)).frequently

#print axioms prepared_raster
#print axioms snapshot_of_fixed_rational_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
