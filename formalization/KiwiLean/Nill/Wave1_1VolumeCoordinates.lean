import KiwiLean.Nill.Wave1_1UniformCountCap
import KiwiLean.Nill.Wave1_1IntegralPresentation

open Set MeasureTheory Filter
open scoped ENNReal Pointwise Topology
namespace KiwiLean.Wave1_1

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I]

/-- A full real lattice basis gives coordinates in which ordinary
Lebesgue volume is precisely lattice-relative volume. -/
theorem lattice_volume_in_coordinates (A : Module.Basis I ℝ E) (P : Set E)
    (hP : NullMeasurableSet P volume) :
    volume.real (A.equivFun '' P) = relativeLatticeVolume A P := by
  classical
  let L := Submodule.span ℤ (range A)
  let B := A.restrictScalars ℤ
  have hB : B.ofZLatticeBasis ℝ L = A := by
    ext i
    rw [Module.Basis.ofZLatticeBasis_apply]
    exact A.restrictScalars_apply ℤ i
  have H := ZLattice.volume_image_eq_volume_div_covolume' L B hP
  rw [hB] at H
  have HC := ZLattice.covolume_eq_measure_fundamentalDomain L volume
    (ZSpan.isAddFundamentalDomain' A volume)
  change volume.real (A.equivFun '' P) = volume.real P / volume.real (ZSpan.fundamentalDomain A)
  rw [measureReal_def,H,HC,ENNReal.toReal_div,ENNReal.toReal_ofReal (measureReal_nonneg)]
  rfl

/-- The affine normalization used for a facet or a lower-dimensional
face cannot change its normalized volume if it preserves dilation counts. -/
theorem equal_relative_volumes_of_equal_counts
    {E' I' J' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    [Fintype I'] [LinearOrder I'] [WellFoundedLT I'] [Nonempty I']
    [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [Fintype J] [Fintype J'] [Nonempty J] [Nonempty J']
    (b : OrthonormalBasis I ℝ E) (A : Module.Basis I ℝ E) (v : J → E)
    (b' : OrthonormalBasis I' ℝ E') (A' : Module.Basis I' ℝ E') (v' : J' → E')
    (hA : ∀ i, v i ∈ Submodule.span ℤ (range A))
    (hA' : ∀ i, v' i ∈ Submodule.span ℤ (range A'))
    (hspan : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤)
    (hspan' : vectorSpan ℝ (convexHull ℝ (range v')) = ⊤)
    (hd : Module.finrank ℝ E = Module.finrank ℝ E')
    (hcount : ∀ n : ℕ, latticePointCount A ((n:ℝ) • convexHull ℝ (range v)) =
      latticePointCount A' ((n:ℝ) • convexHull ℝ (range v'))) :
    relativeLatticeVolume A (convexHull ℝ (range v)) =
      relativeLatticeVolume A' (convexHull ℝ (range v')) := by
  have h := lattice_count_scaled_converges_to_volume b A v hA hspan
  have h' := lattice_count_scaled_converges_to_volume b' A' v' hA' hspan'
  simp_rw [hcount,hd] at h
  exact tendsto_nhds_unique h h'

#print axioms lattice_volume_in_coordinates
#print axioms equal_relative_volumes_of_equal_counts
end KiwiLean.Wave1_1
