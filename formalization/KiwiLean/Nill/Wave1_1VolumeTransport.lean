import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Tactic

open MeasureTheory
open scoped ENNReal
namespace KiwiLean.Wave1_1

/-- Compute volume under an affine chart; translation does not change it. -/
theorem affine_image_volume
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (T : E ≃ₗ[ℝ] E) (p : E) (S : Set E)
    (hS : MeasurableSet (T '' S)) :
    volume ((fun x => T x - p) '' S) =
      ENNReal.ofReal |LinearMap.det T.toLinearMap| * volume S := by
  have himage : (fun x => T x - p) '' S = (fun y => y + p) ⁻¹' (T '' S) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by simp⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, by change T x = z+p at he; change T x - p = z; rw [he]; abel⟩
  rw [himage, (measurePreserving_add_right volume p).measure_preimage hS.nullMeasurableSet,
    T.image_eq_preimage_symm, Measure.addHaar_preimage_linearEquiv]
  rfl

/-- Both the volume and the lattice covolume scale by the same determinant. -/
theorem affine_image_normalized_volume
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I] (b : Module.Basis I ℝ E)
    (T : E ≃ₗ[ℝ] E) (p : E) (S : Set E) (hS : MeasurableSet (T '' S)) :
    volume.real ((fun x => T x - p) '' S) / volume.real (ZSpan.fundamentalDomain (b.map T)) =
      volume.real S / volume.real (ZSpan.fundamentalDomain b) := by
  have htop := affine_image_volume T p S hS
  have hbot : volume (ZSpan.fundamentalDomain (b.map T)) =
      ENNReal.ofReal |LinearMap.det T.toLinearMap| * volume (ZSpan.fundamentalDomain b) := by
    rw [← ZSpan.map_fundamentalDomain b T, T.image_eq_preimage_symm,
      Measure.addHaar_preimage_linearEquiv]
    rfl
  simp only [Measure.real, htop, hbot, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [mul_div_mul_left]
  exact abs_ne_zero.mpr (LinearEquiv.isUnit_det' T).ne_zero

#print axioms affine_image_normalized_volume
end KiwiLean.Wave1_1

