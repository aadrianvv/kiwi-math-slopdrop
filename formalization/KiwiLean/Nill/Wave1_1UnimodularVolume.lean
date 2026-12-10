import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Matrix MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace KiwiLean.Wave1_1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Passing from integral to real coordinates via a unimodular matrix preserves
Lebesgue volume for every measurable set, not just for simplices. -/
theorem unimodular_preimage_volume (A B : Matrix ι ι ℤ) (hAB : A * B = 1)
    (s : Set (ι → ℝ)) (hs : MeasurableSet s) :
    volume ((Matrix.toLin' (A.map (Int.castRingHom ℝ))) ⁻¹' s) = volume s := by
  let Aℝ := A.map (Int.castRingHom ℝ)
  have hunit : IsUnit A.det := by
    refine IsUnit.of_mul_eq_one B.det ?_
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hreal : |Aℝ.det| = 1 := by
    have hz : A.det = 1 ∨ A.det = -1 := Int.isUnit_iff.mp hunit
    rw [show Aℝ.det = (A.det : ℝ) from (RingHom.map_det _ _).symm]
    rcases hz with h | h <;> simp [h]
  have hne : Aℝ.det ≠ 0 := by
    intro h
    simp [h] at hreal
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hne
  have hscale : ENNReal.ofReal |Aℝ.det⁻¹| = 1 := by
    rw [abs_inv, hreal, inv_one, ENNReal.ofReal_one]
  have heval := congrArg (fun μ : Measure (ι → ℝ) => μ s) (hmap.trans (by rw [hscale, one_smul]))
  rw [Measure.map_apply (LinearMap.continuous_of_finiteDimensional _).measurable hs] at heval
  exact heval

/-- The real extension of an integer lattice chart preserves ambient volume. -/
theorem unimodular_image_volume (A B : Matrix ι ι ℤ) (hAB : A * B = 1)
    (s : Set (ι → ℝ)) :
    volume (Matrix.toLin' (A.map (Int.castRingHom ℝ)) '' s) = volume s := by
  have hunit : IsUnit A.det := by
    refine IsUnit.of_mul_eq_one B.det ?_
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin',
    show (A.map (Int.castRingHom ℝ)).det = (A.det : ℝ) from (RingHom.map_det _ _).symm]
  rcases Int.isUnit_iff.mp hunit with h | h <;> simp [h]

/-- Matrix extension commutes with the integral lattice embedding, in every dimension. -/
theorem toLin'_intCast (A : Matrix ι ι ℤ) (x : ι → ℤ) :
    Matrix.toLin' (A.map (Int.castRingHom ℝ)) (fun i => (x i : ℝ)) =
      fun i => ((A.mulVec x) i : ℝ) := by
  ext i
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

/-- Extension neither creates nor loses integral points under an invertible integer change
of coordinates. This is the count-preserving property of an adapted lattice chart. -/
theorem unimodular_integer_range_iff (A B : Matrix ι ι ℤ) (hBA : B * A = 1)
    (x : ι → ℝ) :
    Matrix.toLin' (A.map (Int.castRingHom ℝ)) x ∈ Set.range (fun z : ι → ℤ => fun i => (z i : ℝ))
      ↔ x ∈ Set.range (fun z : ι → ℤ => fun i => (z i : ℝ)) := by
  let a := Matrix.toLin' (A.map (Int.castRingHom ℝ))
  let b := Matrix.toLin' (B.map (Int.castRingHom ℝ))
  have inv : b * a = 1 := by
    change Matrix.toLin' (B.map (Int.castRingHom ℝ)) ∘ₗ
      Matrix.toLin' (A.map (Int.castRingHom ℝ)) = LinearMap.id
    rw [← Matrix.toLin'_mul, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
      ← map_mul, hBA, map_one, Matrix.toLin'_one]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨B.mulVec z, ?_⟩
    change (fun i => ((B.mulVec z) i : ℝ)) = x
    change (fun i => (z i : ℝ)) = a x at hz
    rw [← toLin'_intCast B, hz]
    change b (a x) = x
    change (b * a) x = x
    rw [inv]
    rfl
  · rintro ⟨z, rfl⟩
    exact ⟨A.mulVec z, (toLin'_intCast A z).symm⟩

#print axioms unimodular_integer_range_iff
#print axioms unimodular_image_volume
#print axioms unimodular_preimage_volume

end KiwiLean.Wave1_1

