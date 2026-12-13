import KiwiLean.P5d.BrownianExistence

/-! The continuous path law is determined by the ordinary covariance
matrix of one step, even for walks on different probability spaces. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Matrix Finset
noncomputable section

variable {d : ℕ} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : ProbabilityMeasure Ω} {Q : ProbabilityMeasure Ω'}
    {X : Ω → ℕ → VectorD d} {Y : Ω' → ℕ → VectorD d}

def stepCovariance (X : Ω → ℕ → VectorD d) (μ : Measure Ω) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun i j ↦ covariance (fun ω ↦ X ω 0 i) (fun ω ↦ X ω 0 j) μ)

def weights (L : VectorD d →L[ℝ] ℝ) (i : Fin d) :=
  L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin d ↦ ℝ) i) 1

theorem weights_expansion (L : VectorD d →L[ℝ] ℝ) (x : VectorD d) :
    L x = ∑ i, weights L i * x i := by
  refine (ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin d ↦ ℝ) L x).symm.trans ?_
  refine sum_congr rfl fun i _ ↦ ?_
  let A := L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin d ↦ ℝ) i)
  change A (x i) = A 1 * x i
  rw [mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

theorem weights_ne_zero {L : VectorD d →L[ℝ] ℝ} (h : L ≠ 0) : weights L ≠ 0 := by
  intro he
  apply h
  ext x
  rw [weights_expansion,he]
  simp

theorem WalkIID.variance_matrix (h : WalkIID X (P : Measure Ω)) (L : VectorD d →L[ℝ] ℝ) :
    variance (fun ω ↦ L (X ω 0)) (P : Measure Ω) =
      star (weights L) ⬝ᵥ (stepCovariance X (P : Measure Ω) *ᵥ weights L) := by
  let Z (i : Fin d) (ω : Ω) := weights L i * X ω 0 i
  have hm (i : Fin d) : MemLp (Z i) 2 (P : Measure Ω) := (h.finite i).const_mul _
  have he : (fun ω ↦ L (X ω 0)) = fun ω ↦ ∑ i, Z i ω :=
    funext (fun ω ↦ weights_expansion L _)
  rw [he,variance_fun_sum hm,dotProduct]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_apply_eq_sum,mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  unfold Z
  rw [covariance_const_mul_left,covariance_const_mul_right,Pi.star_apply,star_trivial]
  exact congrArg (weights L i * ·) (mul_comm _ _)

def WalkIID.brownian (h : WalkIID X (P : Measure Ω)) : ProbabilityMeasure (WalkPath d) :=
  h.exists_brownian.choose

theorem WalkIID.brownian_spec (h : WalkIID X (P : Measure Ω)) :
    BrownianMesh X (P : Measure Ω) h.brownian := h.exists_brownian.choose_spec

theorem WalkIID.brownian_eq_of_form (h : WalkIID X (P : Measure Ω))
    (h' : WalkIID Y (Q : Measure Ω'))
    (he : ∀ L : VectorD d →L[ℝ] ℝ,
      variance (fun ω ↦ L (X ω 0)) (P : Measure Ω) =
        variance (fun ω ↦ L (Y ω 0)) (Q : Measure Ω')) :
    h.brownian = h'.brownian := by
  apply h.unique_brownian.unique h.brownian_spec
  refine ⟨h'.brownian_spec.start,h'.brownian_spec.independent,fun m b L ↦ ?_⟩
  rw [he L]
  exact h'.brownian_spec.gaussian m b L

theorem WalkIID.brownian_eq_of_covariance (h : WalkIID X (P : Measure Ω))
    (h' : WalkIID Y (Q : Measure Ω'))
    (he : stepCovariance X (P : Measure Ω) = stepCovariance Y (Q : Measure Ω')) :
    h.brownian = h'.brownian := by
  apply h.brownian_eq_of_form h'
  intro L
  rw [h.variance_matrix,h'.variance_matrix,he]

#print axioms WalkIID.variance_matrix
#print axioms WalkIID.brownian_eq_of_covariance
end
end KiwiLean.P5d
