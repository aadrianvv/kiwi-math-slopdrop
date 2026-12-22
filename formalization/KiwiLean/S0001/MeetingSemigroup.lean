import KiwiLean.S0001.MeetingSpectral
import KiwiLean.S0001.MeetingSmoothing
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open scoped BigOperators Matrix Matrix.Norms.Operator
open Matrix NormedSpace MeasureTheory Set Filter

namespace KiwiLean.S0001

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual exponential semigroup on the mean-zero finite-dimensional
    coordinate space, with generator `-D`. -/
noncomputable def heat (D : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  NormedSpace.exp (t • (-D))

@[simp] theorem heat_zero (D : Matrix ι ι ℝ) : heat D 0 = 1 := by
  simp [heat]

theorem heat_transpose (D : Matrix ι ι ℝ) (t : ℝ) :
    heat Dᵀ t = (heat D t)ᵀ := by
  simp only [heat, ← Matrix.exp_transpose, transpose_smul, transpose_neg]

theorem heat_deriv_left (D : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (heat D) ((-D) * heat D t) t :=
  hasDerivAt_exp_smul_const' (-D) t

theorem heat_deriv_right (D : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (heat D) (heat D t * (-D)) t :=
  hasDerivAt_exp_smul_const (-D) t

/-- `P_t P_t*` for the real finite-dimensional exponential semigroup. -/
noncomputable def heatGram (D : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  heat D t * heat Dᵀ t

@[simp] theorem heatGram_zero (D : Matrix ι ι ℝ) : heatGram D 0 = 1 := by
  simp [heatGram]

theorem heatGram_transpose (D : Matrix ι ι ℝ) (t : ℝ) :
    (heatGram D t)ᵀ = heatGram D t := by
  rw [heatGram, heat_transpose, transpose_mul, transpose_transpose]

theorem heatGram_deriv (D : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (heatGram D) ((-D) * heatGram D t + heatGram D t * (-Dᵀ)) t := by
  have h := (heat_deriv_left D t).mul (heat_deriv_right Dᵀ t)
  convert h using 1 <;> first | rfl | simp [heatGram, Matrix.mul_assoc]

/-- Finite-dimensional trace commutes with the derivative. This is the matrix
    energy identity for the additive reversibilization. -/
theorem heatGram_trace_deriv (S D : Matrix ι ι ℝ)
    (hD : D + Dᵀ = S + S) (t : ℝ) :
    HasDerivAt (fun u => trace (heatGram D u)) (-2 * trace (S * heatGram D t)) t := by
  let L : Matrix ι ι ℝ →L[ℝ] ℝ := (traceLinearMap ι ℝ ℝ).toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivAt t (heatGram_deriv D t)
  change HasDerivAt (fun u => trace (heatGram D u))
    (trace ((-D) * heatGram D t + heatGram D t * (-Dᵀ))) t at h
  have he : trace ((-D) * heatGram D t + heatGram D t * (-Dᵀ)) =
      -2 * trace (S * heatGram D t) := by
    rw [trace_add, neg_mul, mul_neg, trace_neg, trace_neg, trace_mul_comm (heatGram D t) Dᵀ]
    have he' : trace (D * heatGram D t) + trace (Dᵀ * heatGram D t) =
        trace ((D + Dᵀ) * heatGram D t) := by rw [add_mul, trace_add]
    rw [hD, add_mul, trace_add] at he'
    linarith
  rwa [he] at h

/-- The entrywise improper integral of the exponential Gram matrix. -/
noncomputable def heatGramIntegral (D : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  of (fun i j => ∫ t in Ioi (0 : ℝ), heatGram D t i j)

/-- Each matrix coordinate is a continuous linear functional. -/
noncomputable def matrixCoord (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M => M i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Matrix ι ι ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

theorem heatGram_entry_deriv (D : Matrix ι ι ℝ) (i j : ι) (t : ℝ) :
    HasDerivAt (fun u => heatGram D u i j)
      (((-D) * heatGram D t + heatGram D t * (-Dᵀ)) i j) t :=
  (matrixCoord i j).hasFDerivAt.comp_hasDerivAt t (heatGram_deriv D t)

/-- Symmetry of the matrix Gram integral follows from symmetry at each time. -/
theorem heatGramIntegral_symm (D : Matrix ι ι ℝ) :
    (heatGramIntegral D)ᵀ = heatGramIntegral D := by
  ext i j
  change (∫ t in Ioi (0 : ℝ), heatGram D t j i) = ∫ t in Ioi (0 : ℝ), heatGram D t i j
  congr 1
  ext t
  exact congrArg (fun M : Matrix ι ι ℝ => M i j) (heatGram_transpose D t)

/-- The noncommutative Lyapunov equation follows by integrating the actual
    exponential Gram semigroup, coordinate by coordinate. -/
theorem heatGramIntegral_lyapunov (D : Matrix ι ι ℝ)
    (hint : ∀ i j, IntegrableOn (fun t => heatGram D t i j) (Ioi (0 : ℝ)))
    (hlim : ∀ i j, Tendsto (fun t => heatGram D t i j) atTop (nhds 0)) :
    D * heatGramIntegral D + heatGramIntegral D * Dᵀ = 1 := by
  ext i j
  let f : ℝ → ℝ := fun t => ∑ k, (-D i k) * heatGram D t k j
  let g : ℝ → ℝ := fun t => ∑ k, heatGram D t i k * (-Dᵀ k j)
  have hf : IntegrableOn f (Ioi (0 : ℝ)) :=
    integrable_finsetSum _ (fun k _ => (hint k j).const_mul _)
  have hg : IntegrableOn g (Ioi (0 : ℝ)) :=
    integrable_finsetSum _ (fun k _ => (hint i k).mul_const _)
  have hder : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t => heatGram D t i j) (f t + g t) t := by
    intro t ht
    exact heatGram_entry_deriv D i j t
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hder (hf.add hg) (hlim i j)
  rw [integral_add hf hg, heatGram_zero, zero_sub] at h
  have hf' : (∫ t in Ioi (0 : ℝ), f t) = ((-D) * heatGramIntegral D) i j := by
    unfold f
    rw [integral_finsetSum _ (fun k _ => (hint k j).const_mul (-D i k)), Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [integral_const_mul]
    rfl
  have hg' : (∫ t in Ioi (0 : ℝ), g t) = (heatGramIntegral D * (-Dᵀ)) i j := by
    unfold g
    rw [integral_finsetSum _ (fun k _ => (hint i k).mul_const (-Dᵀ k j)), Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [integral_mul_const]
    rfl
  rw [hf', hg', neg_mul, mul_neg] at h
  simp only [Matrix.neg_apply] at h
  change (D * heatGramIntegral D) i j + (heatGramIntegral D * Dᵀ) i j = _
  linarith

/-- Summation over the finite diagonal commutes with integration. -/
theorem heatGramIntegral_trace (D : Matrix ι ι ℝ)
    (hint : ∀ i j, IntegrableOn (fun t => heatGram D t i j) (Ioi (0 : ℝ))) :
    (∫ t in Ioi (0 : ℝ), trace (heatGram D t)) = trace (heatGramIntegral D) := by
  unfold trace
  simp only [Matrix.diag_apply]
  rw [integral_finsetSum _ (fun i _ => hint i i)]
  rfl

/-- The integrated nonreversible Hilbert--Schmidt estimate for the actual
    exponential semigroup, conditional only on the indicated integrability
    and decay. -/
theorem heatGram_trace_integral_le (S D : Matrix ι ι ℝ) (hS : S.PosDef)
    (hD : D + Dᵀ = S + S)
    (hint : ∀ i j, IntegrableOn (fun t => heatGram D t i j) (Ioi (0 : ℝ)))
    (hlim : ∀ i j, Tendsto (fun t => heatGram D t i j) atTop (nhds 0)) :
    (∫ t in Ioi (0 : ℝ), trace (heatGram D t)) ≤ trace S⁻¹ / 2 := by
  rw [heatGramIntegral_trace D hint]
  exact lyapunov_trace_bound S D _ hS hD (heatGramIntegral_symm D)
    (heatGramIntegral_lyapunov D hint hlim)

end KiwiLean.S0001
