module

public import KiwiLean.R402.DominantRootDifferential
public import KiwiLean.R402.MixedJetDifferential
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The first formal coefficient is the implicit root slope

The first coefficient of a polynomial evaluated on actual formal
series is its evaluated gradient paired with the input first
coefficients. Apply this to a labelled root satisfying its equation
on a genuine formal chart line. The degree-one coefficients of its
motion, in the four chart coordinate directions, are exactly the
implicit slopes used by the determinant operator in §4.

This works in the affine convention `u=(1,t)`. The root series
identity is a real input, not an assumption that the supplied
series already has the derivative we need to calculate.
-/

namespace KiwiLean.R402.FormalChartSlope

open scoped BigOperators
open MvPolynomial
open R402.DominantRootDifferential R402.MixedJetDifferential

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private def constantOver : PowerSeries L →ₐ[K] L where
  __ := PowerSeries.constantCoeff
  commutes' r := by simp [PowerSeries.algebraMap_apply]

/-- Exact chain rule modulo the square of the formal line parameter. -/
theorem coeff_one_aeval {σ : Type*} [Fintype σ] (series : σ → PowerSeries L)
    (p : MvPolynomial σ K) :
    PowerSeries.coeff 1 (aeval series p) =
      ∑ i, PowerSeries.coeff 1 (series i) *
        aeval (fun j => PowerSeries.constantCoeff (series j)) (pderiv i p) := by
  classical
  let point := fun j => PowerSeries.constantCoeff (series j)
  have constantHom : (constantOver (K:=K) (L:=L)).comp (aeval series) = aeval point := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [constantOver, point]
  have constant (q : MvPolynomial σ K) :
      PowerSeries.constantCoeff (aeval series q) = aeval point q :=
    DFunLike.congr_fun constantHom q
  change PowerSeries.coeff 1 (aeval series p) =
      ∑ i, PowerSeries.coeff 1 (series i) * aeval point (pderiv i p)
  induction p using MvPolynomial.induction_on with
  | C c => simp [PowerSeries.algebraMap_apply]
  | add p q hp hq =>
      simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
      have kronecker :
          (∑ i, PowerSeries.coeff 1 (series i) * (aeval point p *
            aeval point (pderiv i (X j : MvPolynomial σ K)))) =
            PowerSeries.coeff 1 (series j) * aeval point p := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ neq
          simp [pderiv_X_of_ne (Ne.symm neq)]
        · simp
      simp only [map_mul, aeval_X, PowerSeries.coeff_one_mul, hp, constant,
        pderiv_mul, map_add, mul_add, Finset.sum_add_distrib]
      rw [kronecker, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)

/-- Coordinates `(z(τ),A₀+τA)` of an actual formal path on a root
hypersurface. The other four coordinates are in the order
`A₁₁,A₂₁,A₁₂,A₂₂`. -/
def path (value : Ring5 K →ₐ[K] L) (direction : Fin 4 → L)
    (z : PowerSeries L) : Fin 5 → PowerSeries L :=
  Fin.cases z fun i => PowerSeries.C (value (X i.succ)) + PowerSeries.X * PowerSeries.C (direction i)

private theorem path_base (value : Ring5 K →ₐ[K] L) (direction : Fin 4 → L)
    (z : PowerSeries L) (center : PowerSeries.constantCoeff z = value (X 0)) :
    aeval (fun i => PowerSeries.constantCoeff (path value direction z i)) = value := by
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [aeval_X, path, Fin.cases_zero] using center
  · simp [path]

private theorem path_first_succ (value : Ring5 K →ₐ[K] L) (direction : Fin 4 → L)
    (z : PowerSeries L) (i : Fin 4) :
    PowerSeries.coeff 1 (path value direction z i.succ) = direction i := by
  simp [path, PowerSeries.coeff_mul_C, PowerSeries.coeff_one_X]

/-- Every actual root path with a simple closed root has the same
first coefficient, the implicit derivative in the given direction. -/
theorem root_path_first (value : Ring5 K →ₐ[K] L) (p : Ring5 K)
    (direction : Fin 4 → L) (z : PowerSeries L)
    (center : PowerSeries.constantCoeff z = value (X 0))
    (root : aeval (path value direction z) p = 0)
    (simple : value (pderiv 0 p) ≠ 0) :
    PowerSeries.coeff 1 z =
      ∑ i, direction i * implicitSlope value p i.succ := by
  have chain := coeff_one_aeval (path value direction z) p
  rw [root, map_zero, path_base value direction z center, Fin.sum_univ_succ] at chain
  simp only [show path value direction z (0 : Fin 5) = z from rfl, path_first_succ] at chain
  calc
    PowerSeries.coeff 1 z =
        -(∑ i : Fin 4, direction i * value (pderiv i.succ p)) / value (pderiv 0 p) := by
      apply (eq_div_iff simple).2
      exact eq_neg_of_add_eq_zero_left chain.symm
    _ = ∑ i, direction i * implicitSlope value p i.succ := by
      rw [neg_div, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [implicitSlope]
      ring

def matrixIndex (i : Fin 2 × Fin 2) : Fin 4 :=
  ⟨i.1.val + 2 * i.2.val, by omega⟩

/-- The four chart coefficients of a labelled family, read from the
actual formal lines along the four coordinate vectors. -/
def rootFirstCoefficients (root : (Fin 4 → L) → PowerSeries L) : Fin 2 × Fin 2 → L :=
  fun i => PowerSeries.coeff 1 (root (Pi.single (matrixIndex i) 1))

/-- Nonzero Eq. (9) determinant direction for actual root paths at
the generic point of a dominant, simple root hypersurface. -/
theorem actual_root_determinant_direction [CharZero K]
    (value : Ring5 K →ₐ[K] L) (p : Ring5 K) (nonzero : p ≠ 0)
    (kernel : ∀ g, value g = 0 ↔ p ∣ g)
    (dominant : Function.Injective (((value.comp toChart).comp (rename pointIndex)) :
      MvPolynomial (Fin 3) K →ₐ[K] L))
    (simple : value (pderiv 0 p) ≠ 0)
    (z : (Fin 4 → L) → PowerSeries L)
    (center : ∀ a, PowerSeries.constantCoeff (z a) = value (X 0))
    (root : ∀ a, aeval (path value a (z a)) p = 0) :
    transverseDirection ![1, value (X 0)] (rootFirstCoefficients z) ≠ 0 := by
  classical
  have coefficients (i : Fin 2 × Fin 2) :
      rootFirstCoefficients z i = implicitSlope value p (matrixIndex i).succ := by
    unfold rootFirstCoefficients
    rw [root_path_first value p _ _ (center _) (root _) simple]
    rw [Finset.sum_eq_single (matrixIndex i)]
    · simp
    · intro j _ different
      simp [different]
    · simp
  intro vanishes
  apply generic_determinant_direction_ne_zero value p nonzero kernel dominant simple
  apply Prod.ext
  · have first := congrFun vanishes (0 : Fin 2)
    simpa [transverseDirection, coefficients, matrixIndex] using first
  · have second := congrFun vanishes (1 : Fin 2)
    simpa [transverseDirection, coefficients, matrixIndex] using second

end

end KiwiLean.R402.FormalChartSlope
