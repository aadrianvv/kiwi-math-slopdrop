import KiwiLean.R404.MomentTuples

/-! # The cell integral for separated probe sums

Floor coordinates measured in cell widths make the deterministic
integration domain independent of the mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

abbrev Tuple (k : ℕ) := Fin k → ℝ × ℝ

def scale (γ : ℝ) (i : ℕ) := (↑⌊γ*meshRadius i⌋₊:ℝ)+1

theorem scale_pos (γ : ℝ) (i : ℕ) : 0 < scale γ i := by unfold scale;positivity

theorem label_floor (r : ℕ) (x : ℝ × ℝ) :
    cell r (latticeFloorSite ((r:ℝ)+1) x) = latticeFloorSite 1 x := by
  have axis (y : ℝ) : ⌊((r:ℝ)+1)*y⌋/((r:ℤ)+1) = ⌊y⌋ := by
    have pos : 0 < (r:ℤ)+1 := by omega
    apply le_antisymm
    · apply (Int.ediv_le_iff_le_mul pos).mpr
      rw [Int.floor_lt]
      push_cast
      linarith only [mul_lt_mul_of_pos_left (Int.lt_floor_add_one y)
        (show 0 < (r:ℝ)+1 by positivity)]
    apply (Int.le_ediv_iff_mul_le pos).mpr
    rw [Int.le_floor]
    push_cast
    rw [mul_comm (↑⌊y⌋:ℝ)]
    exact mul_le_mul_of_nonneg_left (Int.floor_le _) (by positivity)
  simp [cell,latticeFloorSite,axis]

def domain (D : Finset Site) (k : ℕ) : Set (Tuple k) :=
  {y | ∀ j, latticeFloorSite 1 (y j) ∈ D}

theorem domain_eq (D : Finset Site) (k : ℕ) : domain D k =
    ⋃ x : Fin k → D, latticeTupleCell 1 (fun j => (x j).val) := by
  ext y
  simp only [domain,mem_ofPred,mem_iUnion,mem_latticeTupleCell_iff zero_lt_one]
  constructor
  · intro h
    exact ⟨fun j => ⟨_,h j⟩,rfl⟩
  rintro ⟨x,eq⟩ j
  exact (congrFun eq j).symm ▸ (x j).property

theorem domain_meas (D : Finset Site) (k : ℕ) : MeasurableSet (domain D k) := by
  rw [domain_eq]
  exact MeasurableSet.iUnion fun _ => measurableSet_latticeTupleCell ..

theorem tuple_finite {k : ℕ} {R : ℝ} (rp : 0 < R) (x : Fin k → Site) :
    (MeasureTheory.volume : Measure (Tuple k)) (latticeTupleCell R x) ≠ ∞ := by
  intro inf
  have eq := measureReal_latticeTupleCell rp x
  rw [measureReal_def,inf,ENNReal.toReal_top] at eq
  exact (show 0 < (R⁻¹)^(2*k) by positivity).ne eq

theorem domain_finite (D : Finset Site) (k : ℕ) :
    (MeasureTheory.volume : Measure (Tuple k)) (domain D k) ≠ ∞ := by
  rw [domain_eq]
  exact (measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.mpr (fun _ _ =>
    lt_top_iff_ne_top.mpr (tuple_finite zero_lt_one _))) |>.ne

def integrateCells {k : ℕ} (R : ℝ) (W : Finset Site) (f : (Fin k → Site) → ℝ) (y : Tuple k) :=
  ∑ x : Fin k → W,
    (latticeTupleCell R (fun j => (x j).val)).indicator (fun _ => f (fun j => (x j).val)) y

theorem integral_cells {k : ℕ} {R : ℝ} (rp : 0 < R) (W : Finset Site) (f : (Fin k → Site) → ℝ) :
    (∫ y, integrateCells R W f y) =
      (R⁻¹)^(2*k) * ∑ x : Fin k → W, f (fun j => (x j).val) := by
  unfold integrateCells
  rw [integral_finsetSum]
  · simp_rw [integral_indicator (measurableSet_latticeTupleCell _ _),setIntegral_const,
      measureReal_latticeTupleCell rp,smul_eq_mul,← Finset.mul_sum]
  intro x _
  apply (integrable_indicator_iff (measurableSet_latticeTupleCell _ _)).mpr
  exact integrableOn_const (tuple_finite rp _) (by finiteness)

theorem cells_eq {k : ℕ} (r : ℕ) (D : Finset Site) (f : (Fin k → Site) → ℝ) (y : Tuple k) :
    integrateCells ((r:ℝ)+1) (support r D) f y =
      if y ∈ domain D k then f (fun j => latticeFloorSite ((r:ℝ)+1) (y j)) else 0 := by
  let R := (r:ℝ)+1
  have rp : 0 < R := by unfold R;positivity
  have eq (j : Fin k) : latticeFloorSite R (y j) ∈ support r D ↔ latticeFloorSite 1 (y j) ∈ D := by
    simp [support,mem_sites,R,label_floor]
  unfold integrateCells
  split
  · next h =>
    let x := fun j : Fin k => (⟨_,(eq j).mpr (h j)⟩ : ↥(support r D))
    rw [Finset.sum_eq_single x]
    · rw [indicator_of_mem ((mem_latticeTupleCell_iff rp _ _).mpr rfl)]
    · intro z _ ne
      refine indicator_of_notMem (fun hz => ne (funext fun j => Subtype.ext ?_)) _
      exact (congrFun ((mem_latticeTupleCell_iff rp _ _).mp hz) j).symm
    simp
  next h =>
    apply Finset.sum_eq_zero
    intro x _
    refine indicator_of_notMem (fun hx => h (fun j => (eq j).mp ?_)) _
    rw [congrFun ((mem_latticeTupleCell_iff rp _ _).mp hx) j]
    exact (x j).property

#print axioms cells_eq
#print axioms integral_cells
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
