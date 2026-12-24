import KiwiLean.R404.Dec24GPSOpenAnnulus
import KiwiLean.R404.Dec23FixedGPSAreaCells

/-! The proper annulus in GPS excludes the inner circle; the historical
stencil weight included it. On our actual half-open Cartesian tile these
two readings agree at **every mesh, for each configuration**, because the
tile is strictly inside the annulus' inner disk. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Metric MeasureTheory Real KiwiLean.R398.Arm Pivotal
open scoped ENNReal NNReal Topology Classical BigOperators

theorem open_area_read_inside {R b : ℝ} (c : PhysicalPlane) (a : ℝ≥0)
    (w : Config) (D : Set (ℝ × ℝ)) (mD : MeasurableSet D)
    (inside : ∀ z : Site, areaPoint R z ∈ D → dist (center z) (R • asComplex c)<R*b/4) :
    (gpsOpenAnnulusMass R b c a w : Measure (ℝ×ℝ)).real D =
      (rawAnnulusMass R b c a w : Measure (ℝ×ℝ)).real D := by
  let V := (areaBoard R b c).filter (fun z => occupiedCircleGate (R • asComplex c) (R*b) w z)
  have eql : (gpsOpenAreaSites R b c w).filter (fun z => areaPoint R z ∈ D) =
      V.filter (fun z => areaPoint R z ∈ D) := by
    ext z
    constructor
    · intro h
      obtain ⟨op,cell⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp op).1,cell⟩
    · intro h
      obtain ⟨closed,cell⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨closed,inside z cell⟩,cell⟩
  change (areaClusterMeasure R a (gpsOpenAreaSites R b c w)).toMeasure.real D =
      (areaClusterMeasure R a V).toMeasure.real D
  rw [weighted_atoms_on_borel _ _ _ _ mD,weighted_atoms_on_borel _ _ _ _ mD,
    ←Finset.sum_filter,←Finset.sum_filter,eql]

/-- Every mesh centre in the named cell has a scaled Euclidean distance
at most twice the cell half-width, independently of any truncation of
other deck indices or rounding in the outer/root window. -/
theorem inside_open_face_of_fixed_cell {m : ℕ} (β : ℝ) {h R b : ℝ} (hp : 0<h)
    (rp : 0<R) (margin : 2*h<b/4) (j : CartesianDeck m) (z : Site)
    (cell : areaPoint R z ∈ fixedGpsTile β h j) :
    dist (center z) (R • asComplex (deckCenter h j))<R*b/4 := by
  have coord (i : Fin 2) : patchCoordinate (areaPoint R z) i=(scaledEquilateral R z) i := by
    unfold patchCoordinate areaPoint
    rw [areaAxialChart.symm_apply_apply,←unscale_actual_center rp z,inv_smul_smul₀ rp.ne']
    fin_cases i <;> rfl
  have idx : scaledAddress R h z = (fun i => (j i : ℤ)) := by
    funext i
    apply Int.floor_eq_iff.mpr
    simpa only [coord] using cell.2 i
  have near := center_closed_disk_cover R hp (le_refl (2*h)) z
  change dist (scaledEquilateral R z) (cartesianTileCenter h (scaledAddress R h z)) ≤ 2*h at near
  rw [idx] at near
  have cv : R • asComplex (scaledEquilateral R z)=center z  := unscale_actual_center rp z
  rw [←cv,dist_smul₀,Real.norm_eq_abs,abs_of_pos rp,asComplex_dist]
  exact (mul_lt_mul_of_pos_left (near.trans_lt margin) rp).trans_eq (by ring)

theorem open_annulus_reads_actual_fixed_cell {m : ℕ} (β : ℝ) {h R b : ℝ} (hp : 0<h)
    (rp : 0<R) (margin : 2*h<b/4) (j : CartesianDeck m) (a : ℝ≥0) (w : Config) :
    (gpsOpenAnnulusMass R b (deckCenter h j) a w : Measure (ℝ×ℝ)).real (fixedGpsTile β h j) =
    (gpsPhysicalArea R b (deckCenter h j) a w : Measure (ℝ×ℝ)).real (fixedGpsTile β h j) :=
  open_area_read_inside _ _ _ _ (measurable_fixedGpsTile _ _ _)
    (inside_open_face_of_fixed_cell β hp rp margin j)

#print axioms open_annulus_reads_actual_fixed_cell
end KiwiLean.R404.Triangular.RecordCross
end
