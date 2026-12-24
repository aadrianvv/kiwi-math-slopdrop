import KiwiLean.R404.TriangularVolumeSpatialCells
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! No boundary smoothness or counting asymptotics. A selected triangular
site owns exactly its half-open axial lattice cell, disjoint from every
other. Thickened tests of any compact Lebesgue-null set therefore cost
arbitrarily little normalized lattice area, uniformly in the finite board. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Metric MeasureTheory Real
open scoped ENNReal NNReal Topology BoundedContinuousFunction Classical BigOperators

def gpsMeshSite (z : Site) : ℝ × ℝ := ((z.1:ℝ),(z.2:ℝ))

private theorem dist_inside_mosaic {R : ℝ} (z : Site) {v : ℝ × ℝ}
    (hv : v ∈ latticeCoordinateCell R z) :
    dist (R⁻¹ • gpsMeshSite z) v ≤ R⁻¹ := by
  have coord (i : ℤ) (y : ℝ) (lo : (i:ℝ)/R ≤ y) (hi : y < ((i:ℝ)+1)/R) :
      dist (R⁻¹*(i:ℝ)) y ≤ R⁻¹ := by
    rw [Real.dist_eq,←div_eq_inv_mul,abs_of_nonpos (sub_nonpos.mpr lo)]
    rw [add_div,one_div] at hi
    linarith
  rw [Prod.dist_eq,max_le_iff]
  exact ⟨coord _ _ hv.1.1 hv.1.2,coord _ _ hv.2.1 hv.2.2⟩

theorem floor_mosaic_area {R : ℝ} (rp : 0 < R) (W : Finset Site) :
    (volume : Measure (ℝ × ℝ)).real (⋃ z∈W, latticeCoordinateCell R z) =
      (R⁻¹)^2*(W.card : ℝ) := by
  have dis : (W : Set Site).PairwiseDisjoint (latticeCoordinateCell R) := by
    intro x _ y _ neq
    apply Set.disjoint_left.mpr
    intro v xv yv
    exact neq (((mem_latticeCoordinateCell_iff rp x v).mp xv).symm.trans
      ((mem_latticeCoordinateCell_iff rp y v).mp yv))
  have fin (z : Site) : (volume : Measure (ℝ × ℝ)) (latticeCoordinateCell R z) ≠ ∞ := by
    intro inf
    have e := measureReal_latticeCoordinateCell rp z
    rw [measureReal_def,inf,ENNReal.toReal_top] at e
    have pos : 0 < (R⁻¹)^2 := by positivity
    linarith
  rw [measureReal_biUnion_finset dis (fun z _ => measurableSet_latticeCoordinateCell R z) (fun z _ => fin z)]
  simp [measureReal_latticeCoordinateCell rp,mul_comm]

/-- Every compact zero-area obstacle has a continuous bounded majorant of
its indicator whose microscopic normalized sums, on ANY finite, even
mesh-dependent board, are eventually arbitrarily small. -/
theorem compact_null_microscopic_tents (K : Set (ℝ × ℝ)) (compact : IsCompact K)
    (null : (volume : Measure (ℝ × ℝ)) K = 0) {ε : ℝ} (ep : 0 < ε) :
    ∃ φ : (ℝ × ℝ) →ᵇ ℝ≥0, (∀ x∈K, 1 ≤ φ x) ∧
      ∀ᶠ R : ℝ in atTop, ∀ W : Finset Site,
        (R⁻¹)^2 * ∑ z∈W, (φ (R⁻¹ • gpsMeshSite z) : ℝ) ≤ ε := by
  have small := tendsto_measure_cthickening_of_isCompact (μ := (volume : Measure (ℝ × ℝ))) compact
  rw [null] at small
  have re : Tendsto (fun r : ℝ => (volume : Measure (ℝ × ℝ)).real (cthickening r K))
      (𝓝 0) (𝓝 0) := by
    simpa only [measureReal_def,Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (show (0:ℝ≥0∞) ≠ ∞ from ENNReal.zero_ne_top)).comp small
  have seq := re.comp tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j,hj⟩ := (seq.eventually_lt_const ep).exists
  let d : ℝ := (1 / ((j:ℝ)+1))/2
  have dp : 0 < d := by dsimp [d]; positivity
  have dd : d+d = 1/((j:ℝ)+1) := by dsimp [d]; ring
  let φ := thickenedIndicator dp K
  refine ⟨φ,fun x hx => (thickenedIndicator_one dp K hx).ge,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_inv_atTop_zero.eventually_lt_const dp] with R rp invsmall W
  let loc (z : Site) := R⁻¹ • gpsMeshSite z
  let N := W.filter (fun z => loc z ∈ thickening d K)
  have summ : ∑ z∈W, (φ (loc z) : ℝ) ≤ (N.card : ℝ) := by
    calc
      _ ≤ ∑ z∈W, if loc z ∈ thickening d K then (1:ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro z _
        by_cases hit : loc z ∈ thickening d K
        · rw [ite_eq_left hit]; exact_mod_cast thickenedIndicator_le_one dp K (loc z)
        · rw [ite_eq_right hit]; exact_mod_cast (thickenedIndicator_zero dp K hit).le
      _ = _ := by rw [←Finset.sum_filter]; simp [N]
  have sub : (⋃ z∈N, latticeCoordinateCell R z) ⊆ cthickening (d+d) K := by
    intro v h
    obtain ⟨z,zn,zv⟩ := mem_iUnion₂.mp h
    obtain ⟨w,wK,near⟩ := mem_thickening_iff.mp (Finset.mem_filter.mp zn).2
    have rounding := dist_inside_mosaic z zv
    apply mem_cthickening_of_dist_le v w (d+d) K wK
    calc
      dist v w ≤ dist v (loc z)+dist (loc z) w := dist_triangle _ _ _
      _ ≤ d+d := add_le_add (by rw [dist_comm]; exact rounding.trans invsmall.le) near.le
  calc
    _ ≤ (R⁻¹)^2 * (N.card:ℝ) := mul_le_mul_of_nonneg_left summ (sq_nonneg _)
    _ = _ := (floor_mosaic_area rp N).symm
    _ ≤ (volume : Measure (ℝ × ℝ)).real (cthickening (d+d) K) :=
      measureReal_mono sub compact.isBounded.cthickening.measure_lt_top.ne
    _ ≤ ε := by rw [dd]; exact hj.le

#print axioms floor_mosaic_area
#print axioms compact_null_microscopic_tents
end KiwiLean.R404.Triangular.RecordCross
end
