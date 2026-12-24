import KiwiLean.R404.TriangularVolumeTupleExpansion
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! R404 VOLUME §1, continuum handoff: the actual lattice moments
are exactly integrals of a measurable, piecewise-constant rescaled
multipoint probability. This uses coordinates in the triangular
basis, hence coordinate Lebesgue measure; the equilateral area
Jacobian is a separate change of coordinates, not built in here. -/

noncomputable section

open Set MeasureTheory Finset
open scoped ENNReal Classical Real BigOperators

namespace KiwiLean.R404.Triangular

def latticeCoordinateCell (R : ℝ) (x : Site) : Set (ℝ × ℝ) :=
  Ico ((x.1 : ℝ)/R) (((x.1 : ℝ)+1)/R) ×ˢ Ico ((x.2 : ℝ)/R) (((x.2 : ℝ)+1)/R)

def latticeFloorSite (R : ℝ) (y : ℝ × ℝ) : Site := (⌊R*y.1⌋,⌊R*y.2⌋)

theorem mem_latticeCoordinateCell_iff {R : ℝ} (hR : 0 < R) (x : Site) (y : ℝ × ℝ) :
    y ∈ latticeCoordinateCell R x ↔ latticeFloorSite R y = x := by
  change (((x.1 : ℝ)/R ≤ y.1 ∧ y.1 < ((x.1 : ℝ)+1)/R) ∧
    ((x.2 : ℝ)/R ≤ y.2 ∧ y.2 < ((x.2 : ℝ)+1)/R)) ↔ (⌊R*y.1⌋,⌊R*y.2⌋) = x
  rw [Prod.ext_iff,Int.floor_eq_iff,Int.floor_eq_iff,div_le_iff₀ hR,lt_div_iff₀ hR,
    div_le_iff₀ hR,lt_div_iff₀ hR]
  rw [mul_comm y.1 R,mul_comm y.2 R]

theorem measurableSet_latticeCoordinateCell (R : ℝ) (x : Site) :
    MeasurableSet (latticeCoordinateCell R x) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem measureReal_latticeCoordinateCell {R : ℝ} (hR : 0 < R) (x : Site) :
    (volume : Measure (ℝ × ℝ)).real (latticeCoordinateCell R x) = (R⁻¹)^2 := by
  change ((volume : Measure ℝ).prod volume).real (latticeCoordinateCell R x) = _
  rw [latticeCoordinateCell,measureReal_prod_prod,measureReal_def,measureReal_def,Real.volume_Ico,Real.volume_Ico]
  have he (z : ℤ) : ((z : ℝ)+1)/R - (z : ℝ)/R = R⁻¹ := by ring
  rw [he,he,ENNReal.toReal_ofReal (inv_nonneg.mpr hR.le),pow_two]

def latticeTupleCell {m : ℕ} (R : ℝ) (x : Fin m → Site) : Set (Fin m → ℝ × ℝ) :=
  Set.pi univ fun i => latticeCoordinateCell R (x i)

theorem mem_latticeTupleCell_iff {R : ℝ} (hR : 0 < R) {m : ℕ} (x : Fin m → Site)
    (y : Fin m → ℝ × ℝ) :
    y ∈ latticeTupleCell R x ↔ (fun i => latticeFloorSite R (y i)) = x := by
  simp only [latticeTupleCell,Set.mem_pi,Set.mem_univ,true_implies,mem_latticeCoordinateCell_iff hR]
  exact ⟨funext,fun h i => congrFun h i⟩

theorem measurableSet_latticeTupleCell {m : ℕ} (R : ℝ) (x : Fin m → Site) :
    MeasurableSet (latticeTupleCell R x) :=
  MeasurableSet.univ_pi fun _ => measurableSet_latticeCoordinateCell _ _

theorem measureReal_latticeTupleCell {R : ℝ} (hR : 0 < R) {m : ℕ} (x : Fin m → Site) :
    (volume : Measure (Fin m → ℝ × ℝ)).real (latticeTupleCell R x) = (R⁻¹)^(2*m) := by
  rw [measureReal_def,latticeTupleCell,volume_pi_pi,ENNReal.toReal_prod]
  simp only [← measureReal_def,measureReal_latticeCoordinateCell hR,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,pow_mul]

def volumeSpatialDensity (p : Set.Icc (0 : ℝ) 1) (R K : ℝ) (m : ℕ) (y : Fin m → ℝ × ℝ) : ℝ :=
  ∑ x : Fin m → latticeBox (K*R), (latticeTupleCell R fun i => (x i).val).indicator
    (fun _ => R^(armExponent*((m+1 : ℕ) : ℝ)) *
      (siteLaw p).real (jointOrigin (Fin.cons 0 (fun i => (x i).val)))) y

theorem measurable_volumeSpatialDensity (p : Set.Icc (0 : ℝ) 1) (R K : ℝ) (m : ℕ) :
    Measurable (volumeSpatialDensity p R K m) := by
  unfold volumeSpatialDensity
  exact Finset.measurable_sum _ fun x _ => measurable_const.indicator (measurableSet_latticeTupleCell _ _)

theorem volumeSpatialDensity_nonneg (p : Set.Icc (0 : ℝ) 1) (R K : ℝ) (hR : 0 ≤ R) (m : ℕ)
    (y : Fin m → ℝ × ℝ) : 0 ≤ volumeSpatialDensity p R K m y := by
  unfold volumeSpatialDensity
  apply Finset.sum_nonneg
  intro x _
  exact indicator_nonneg (fun _ _ => mul_nonneg (Real.rpow_nonneg hR _)
    measureReal_nonneg) y

/-- At every continuum point, the unique half-open cell determines
the actual rounded tuple; no exceptional tie set is needed. -/
theorem volumeSpatialDensity_eq_floor {R : ℝ} (hR : 0 < R) (p : Set.Icc (0 : ℝ) 1)
    (K : ℝ) (m : ℕ) (y : Fin m → ℝ × ℝ) :
    volumeSpatialDensity p R K m y =
      if ∀ i, latticeFloorSite R (y i) ∈ latticeBox (K*R) then
        R^(armExponent*((m+1 : ℕ) : ℝ)) *
          (siteLaw p).real (jointOrigin (Fin.cons 0 (fun i => latticeFloorSite R (y i))))
      else 0 := by
  unfold volumeSpatialDensity
  by_cases h : ∀ i, latticeFloorSite R (y i) ∈ latticeBox (K*R)
  · let x : Fin m → latticeBox (K*R) := fun i => ⟨latticeFloorSite R (y i),h i⟩
    rw [ite_eq_left h,Finset.sum_eq_single x]
    · have h' : y ∈ latticeTupleCell R (fun i => (x i).val) :=
        (mem_latticeTupleCell_iff hR _ _).mpr rfl
      rw [indicator_of_mem h']
    · intro z _ hne
      refine indicator_of_notMem (fun hz => hne (funext fun i => Subtype.ext ?_)) _
      exact (congrFun ((mem_latticeTupleCell_iff hR _ _).mp hz) i).symm
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro x _
    refine indicator_of_notMem (fun hx => h (fun i => ?_)) _
    rw [congrFun ((mem_latticeTupleCell_iff hR _ _).mp hx) i]
    exact (x i).property

theorem integral_volumeSpatialDensity_eq {R : ℝ} (hR : 0 < R) (p : Set.Icc (0 : ℝ) 1)
    (K : ℝ) {m : ℕ} (hm : 0 < m) :
    (∫ y, volumeSpatialDensity p R K m y) =
      R^armExponent * ∫ ω, (truncatedVolume (K*R) ω / R^volumeExponent)^m ∂siteLaw p := by
  have hI : (∫ ω, (truncatedVolume (K*R) ω / R^volumeExponent)^m ∂siteLaw p) =
      (∫ ω, truncatedVolume (K*R) ω ^ m ∂siteLaw p)/(R^volumeExponent)^m := by
    simp_rw [div_pow,div_eq_mul_inv,integral_mul_const]
  have hW : R^(armExponent*((m+1 : ℕ) : ℝ)) * (R⁻¹)^(2*m) =
      R^armExponent / (R^volumeExponent)^m := by
    rw [inv_pow,← Real.rpow_natCast R (2*m),← Real.rpow_natCast (R^volumeExponent) m,
      ← Real.rpow_mul hR.le,div_eq_mul_inv,← Real.rpow_neg hR.le,← Real.rpow_neg hR.le,
      ← Real.rpow_add hR,← Real.rpow_add hR]
    congr 1
    push_cast
    unfold armExponent volumeExponent
    ring
  unfold volumeSpatialDensity
  rw [integral_finsetSum]
  · have hh (x : Fin m → latticeBox (K*R)) :
        (∫ y, (latticeTupleCell R fun i => (x i).val).indicator
          (fun _ => R^(armExponent*((m+1 : ℕ) : ℝ)) *
            (siteLaw p).real (jointOrigin (Fin.cons 0 (fun i => (x i).val)))) y) =
          (R^armExponent / (R^volumeExponent)^m) *
            (siteLaw p).real (jointOrigin (Fin.cons 0 (fun i => (x i).val))) := by
      rw [integral_indicator (measurableSet_latticeTupleCell _ _),setIntegral_const,
        measureReal_latticeTupleCell hR,smul_eq_mul,← hW]
      ring
    simp_rw [hh,← Finset.mul_sum,← integral_truncatedVolume_pow_eq_anchored_sum (K*R) hm p,hI]
    ring
  · intro x _
    apply (integrable_indicator_iff (measurableSet_latticeTupleCell _ _)).mpr
    refine integrableOn_const ?_ (by finiteness)
    intro hInf
    have hh := measureReal_latticeTupleCell hR (fun i => (x i).val)
    rw [measureReal_def,hInf,ENNReal.toReal_top] at hh
    have hpos : 0 < (R⁻¹)^(2*m) := by positivity
    linarith

#print axioms volumeSpatialDensity_eq_floor
#print axioms integral_volumeSpatialDensity_eq

end KiwiLean.R404.Triangular
