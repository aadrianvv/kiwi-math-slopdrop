import KiwiLean.S0006.GaussianColumns
import KiwiLean.S0006.GramRotation
import KiwiLean.S0006.GaussianRightMatrix
import KiwiLean.S0006.GaussianAlign

/-! The exact finite-sample distribution of the Gaussian inverse-Gram
quadratic form at an arbitrary deterministic slope vector, including zero. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory WithLp Matrix
open scoped ENNReal Matrix InnerProductSpace BigOperators
variable {I : Type*} [Fintype I]

theorem gaussian_inverseGramQ_law {k : ℕ} (hk : k < Fintype.card I)
    (h : EuclideanSpace ℝ (Fin (k+1))) :
    (gaussianColumns I (Fin (k+1))).map (fun w => inverseGramQ w (fun j => h j)) =
      (chiSquaredLaw (Fintype.card I - k : ℕ)).map (fun t => ‖h‖^2 * t⁻¹) := by
  let e := (Pi.single (Fin.last k) (1:ℝ) : Fin (k+1) → ℝ)
  let μ := gaussianColumns I (Fin (k+1))
  let ν := chiSquaredLaw (Fintype.card I - k : ℕ)
  obtain ⟨u,hu⟩ := exists_align_coordinate h (Fin.last k)
  let T (w : Fin (k+1) → EuclideanSpace ℝ I) := mixedColumns w (orthogonalMix u)
  have he : (fun j => (u h) j) = ‖h‖ • e := by
    funext j
    rw [hu]
    by_cases hj : j=Fin.last k
    · subst j; simp [e]
    · simp [e,hj]
  have hT : μ.map T = μ := gaussianColumns_mix_invariant u
  have hmT : Measurable T := by
    change Measurable (fun w : Fin (k+1)→EuclideanSpace ℝ I =>
      fun i => ∑ j, orthogonalMix u j i • w j)
    fun_prop
  have Qcov (w : Fin (k+1) → EuclideanSpace ℝ I) :
      inverseGramQ (T w) (fun j => (u h) j) = inverseGramQ w (fun j => h j) := by
    change inverseGramQ (mixedColumns w (orthogonalMix u)) (fun j => (u h) j) = _
    rw [inverseGramQ_orthogonal_columns _ _ (orthogonalMix_transpose_mul _) (orthogonalMix_mul_transpose _),
      orthogonalMix_mulVec_apply]
  have hlast : μ.map (fun w => inverseGramQ w e) = ν.map (fun t => t⁻¹) := by
    have hh := gaussian_inverse_gram_last_law (F:=EuclideanSpace ℝ I) (k:=k)
      (by simpa using hk)
    simpa [μ,ν,e,gaussianColumnLaw,gaussianColumns] using hh
  calc
    _ = μ.map ((fun w => inverseGramQ w (fun j => (u h) j)) ∘ T) := by
      exact Measure.map_congr (Filter.Eventually.of_forall fun w => (Qcov w).symm)
    _ = μ.map (fun w => inverseGramQ w (fun j => (u h) j)) := by
      rw [← Measure.map_map (measurable_inverseGramQ _) hmT,hT]
    _ = (μ.map (fun w => inverseGramQ w e)).map (fun t : ℝ => ‖h‖^2*t) := by
      rw [Measure.map_map (by fun_prop) (measurable_inverseGramQ _),he]
      exact Measure.map_congr (Filter.Eventually.of_forall fun w => inverseGramQ_smul_vector w e ‖h‖)
    _ = _ := by
      rw [hlast,Measure.map_map (by fun_prop) (by fun_prop)]; rfl

end KiwiLean.S0006
#print axioms KiwiLean.S0006.gaussian_inverseGramQ_law
