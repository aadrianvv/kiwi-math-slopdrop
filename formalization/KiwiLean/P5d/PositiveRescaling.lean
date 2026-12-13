import KiwiLean.P5d.CanonicalBrownian
import KiwiLean.P5d.ExponentUpper

/-! Positive changes of units preserve both discrete orders exactly.
The law of a rescaled walk is centered iid with the conjugated step
covariance; coordinates in the same step need not be independent. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Matrix Finset Real
noncomputable section

variable {d : ℕ} {u : VectorD d} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℕ → VectorD d} {S : Matrix (Fin d) (Fin d) ℝ}

def reweight (u x : VectorD d) (i : Fin d) : ℝ := u i * x i

theorem reweight_walk (u : VectorD d) (x : ℕ → VectorD d) (i : ℕ) (r : Fin d) :
    walk (reweight u ∘ x) i r = u r * walk x i r := by
  simp only [walk,Finset.sum_apply,Function.comp_apply,reweight,mul_sum]

theorem reweight_strict (hu : ∀ i, 0 < u i) (x : ℕ → VectorD d) (n : ℕ) :
    strictLis n (reweight u ∘ x) = strictLis n x := by
  have hh (i j : ℕ) : StrictStep (walk (reweight u ∘ x) i) (walk (reweight u ∘ x) j) ↔
      StrictStep (walk x i) (walk x j) := by
    refine forall_congr' (fun r ↦ ?_)
    rw [reweight_walk,reweight_walk,mul_lt_mul_iff_right₀ (hu r)]
  have he : Chain StrictStep (walk (reweight u ∘ x)) = Chain StrictStep (walk x) := by
    funext s
    simp only [Chain,hh]
  exact congrArg (optimum (range n)) he

theorem reweight_weak (hu : ∀ i, 0 < u i) (x : ℕ → VectorD d) (n : ℕ) :
    weakLis n (reweight u ∘ x) = weakLis n x := by
  have hh (i j : ℕ) : walk (reweight u ∘ x) i ≤ walk (reweight u ∘ x) j ↔
      walk x i ≤ walk x j := by
    refine forall_congr' (fun r ↦ ?_)
    rw [reweight_walk,reweight_walk,mul_le_mul_iff_right₀ (hu r)]
  have he : Chain (· ≤ ·) (walk (reweight u ∘ x)) = Chain (· ≤ ·) (walk x) := by
    funext s
    simp only [Chain,hh]
  exact congrArg (optimum (range n)) he

theorem WalkIID.reweighted (h : WalkIID X μ) (u : VectorD d) :
    WalkIID (fun ω ↦ reweight u ∘ X ω) μ := by
  have hm : Measurable (reweight u) :=
    measurable_pi_iff.mpr (fun i ↦ measurable_const.mul (measurable_pi_apply i))
  refine ⟨measurable_pi_iff.mpr (fun i ↦ hm.comp ((measurable_pi_apply i).comp h.measurable)),
    h.independent.comp (fun _ ↦ reweight u) (fun _ ↦ hm),
    fun i ↦ (h.identical i).comp hm,?_,fun i ↦ (h.finite i).const_mul _⟩
  intro i
  simp only [Function.comp_apply,reweight,integral_const_mul,h.centered,mul_zero]

theorem reweight_covariance (X : Ω → ℕ → VectorD d) (μ : Measure Ω) (u : VectorD d) :
    stepCovariance (fun ω ↦ reweight u ∘ X ω) μ =
      diagonal u * stepCovariance X μ * diagonal u := by
  ext i j
  rw [mul_diagonal,diagonal_mul]
  simp only [stepCovariance,Matrix.of_apply,Function.comp_apply,reweight,
    covariance_const_mul_left,covariance_const_mul_right]
  ring

theorem reweight_posDef (hs : S.PosDef) (hu : ∀ i, 0 < u i) :
    (diagonal u * S * diagonal u).PosDef := by
  have h : (diagonal u).PosDef := posDef_diagonal_iff.mpr hu
  have ht := hs.conjTranspose_mul_mul_same h.mulVec_injective
  rwa [h.isHermitian.eq] at ht

theorem diagonal_sqrt_mul (S : Matrix (Fin d) (Fin d) ℝ) {c : ℝ} (hc : 0 < c) :
    diagonal (fun _ ↦ √c) * S * diagonal (fun _ ↦ √c) = c • S := by
  ext i j
  rw [mul_diagonal,diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  calc
    _ = (√c)^2 * S i j := by ring
    _ = _ := by rw [Real.sq_sqrt hc.le]

theorem scalar_posDef (hs : S.PosDef) {c : ℝ} (hc : 0 < c) : (c • S).PosDef := by
  rw [← diagonal_sqrt_mul S hc]
  exact reweight_posDef hs (fun _ ↦ Real.sqrt_pos.mpr hc)

#print axioms reweight_strict
#print axioms reweight_weak
#print axioms WalkIID.reweighted
#print axioms reweight_covariance
#print axioms scalar_posDef
end
end KiwiLean.P5d
