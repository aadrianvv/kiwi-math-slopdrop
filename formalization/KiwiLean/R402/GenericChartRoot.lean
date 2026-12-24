module

public import KiwiLean.R402.GrassmannianSquareZero
public import KiwiLean.R402.FormalChartSlope
public import KiwiLean.R402.PrimitiveRootEquation
public import KiwiLean.R402.FormalRootMotion
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

/-!
# The actual generic chart root and its determinant direction

The coefficient ring is the same four-coordinate chart ring as in
the graph-plane argument. Splitting off the affine root coordinate
identifies its univariate primitive equation with the five-variable
root hypersurface. Evaluation in the actual adjoined root field
has the exact principal kernel and a simple root slope. The latter
lets the genuine formal paths be constructed, so the earlier
determinant-direction lemma no longer needs to postulate paths
or a principal kernel for a generic irreducible factor.
-/

namespace KiwiLean.R402.GenericChartRoot

open MvPolynomial
open R402.GrassmannianSquareZero R402.DominantRootDifferential
open R402.PrimitiveRootEquation R402.FormalRootMotion
open R402.FormalChartSlope R402.MixedJetDifferential

noncomputable section

variable {K : Type*} [Field K]

abbrev ChartCoeffs (K : Type*) [Field K] := MvPolynomial Chart K
abbrev FunctionField (K : Type*) [Field K] := FractionRing (ChartCoeffs K)

/-- Column-first order: `A₁₁,A₂₁,A₁₂,A₂₂`. -/
def chartEntry : Fin 4 ≃ Chart :=
  ((Equiv.prodComm (Fin 2) (Fin 2)).trans finProdFinEquiv).symm

/-- The root, coordinate 0, is the only ordinary polynomial variable. -/
def chartSplit : Ring5 K ≃ₐ[K] Polynomial (ChartCoeffs K) :=
  (MvPolynomial.finSuccEquiv K 4).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.renameEquiv K chartEntry))

theorem chartSplit_C (r : K) :
    chartSplit (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
  simp [chartSplit, MvPolynomial.finSuccEquiv_apply]

theorem chartSplit_root :
    chartSplit (MvPolynomial.X 0 : Ring5 K) = Polynomial.X := by
  simp [chartSplit, MvPolynomial.finSuccEquiv_X_zero]

theorem chartSplit_matrix (i : Fin 4) :
    chartSplit (MvPolynomial.X i.succ : Ring5 K) =
      Polynomial.C (MvPolynomial.X (chartEntry i)) := by
  simp [chartSplit, MvPolynomial.finSuccEquiv_X_succ]

theorem chartSplit_derivative (p : Ring5 K) :
    chartSplit (pderiv 0 p) = (chartSplit p).derivative := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [pderiv_C, map_zero, chartSplit_C, Polynomial.derivative_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [pderiv_mul, map_add, map_mul, map_mul, hp, map_mul, Polynomial.derivative_mul]
    congr 1
    apply congrArg (chartSplit p * ·)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [chartSplit_root]
    · simp [pderiv_X_of_ne (Fin.succ_ne_zero j), chartSplit_matrix]

/-- A gcd on the polynomial UFD used only to choose its primitive
numerator. No extra coefficient-ring hypothesis. -/
@[instance_reducible]
def chartNormalization (K : Type*) [Field K] : NormalizedGCDMonoid (ChartCoeffs K) :=
  Classical.choice inferInstance

attribute [local instance] chartNormalization

def equation (g : Polynomial (FunctionField K)) : Ring5 K :=
  chartSplit.symm (primitiveNumerator g)

def value (g : Polynomial (FunctionField K)) : Ring5 K →ₐ[K] AdjoinRoot g where
  toRingHom := (genericEval g).comp (chartSplit (K:=K)).toRingHom
  commutes' r := by
    change AdjoinRoot.mk g ((chartSplit (MvPolynomial.C r)).map
        (algebraMap (ChartCoeffs K) (FunctionField K))) = algebraMap K (AdjoinRoot g) r
    rw [chartSplit_C, Polynomial.map_C]
    change (algebraMap (FunctionField K) (AdjoinRoot g))
      ((algebraMap (ChartCoeffs K) (FunctionField K)) (algebraMap K (ChartCoeffs K) r)) =
        algebraMap K (AdjoinRoot g) r
    rw [← IsScalarTower.algebraMap_apply K (ChartCoeffs K) (FunctionField K),
      ← IsScalarTower.algebraMap_apply K (FunctionField K) (AdjoinRoot g)]

theorem value_root (g : Polynomial (FunctionField K)) : value g (X 0) = AdjoinRoot.root g := by
  change AdjoinRoot.mk g ((chartSplit (X 0 : Ring5 K)).map
    (algebraMap (ChartCoeffs K) (FunctionField K))) = _
  rw [chartSplit_root, Polynomial.map_X, AdjoinRoot.mk_X]

theorem equation_ne_zero (g : Polynomial (FunctionField K)) : equation g ≠ 0 := by
  rw [show (0 : Ring5 K) = (chartSplit (K:=K)).symm 0 by rw [map_zero]]
  exact (chartSplit (K:=K)).symm.injective.ne (numerator_nonzero g)

theorem equation_kernel (g : Polynomial (FunctionField K)) (nonzero : g ≠ 0) (p : Ring5 K) :
    value g p = 0 ↔ equation g ∣ p := by
  change genericEval g (chartSplit p) = 0 ↔ _
  rw [generic_eval_kernel g nonzero]
  exact ⟨fun h => by simpa [equation] using map_dvd (chartSplit (K:=K)).symm h,
    fun h => by simpa [equation] using map_dvd (chartSplit (K:=K)) h⟩

theorem equation_simple (g : Polynomial (FunctionField K)) [Fact (Irreducible g)]
    (separable : g.Separable) : value g (pderiv 0 (equation g)) ≠ 0 := by
  change genericEval g (chartSplit (pderiv 0 (equation g))) ≠ 0
  rw [chartSplit_derivative, equation, AlgEquiv.apply_symm_apply]
  exact generic_eval_derivative_ne_zero g separable

variable (g : Polynomial (FunctionField K)) [Fact (Irreducible g)]

/-- Move the four chart coordinates, retaining the univariate root
variable in the actual polynomial family. -/
def familyCoeffs (direction : Fin 4 → AdjoinRoot g) : ChartCoeffs K →ₐ[K] PowerSeries (AdjoinRoot g) :=
  aeval (fun i =>
    PowerSeries.C (value g (X (chartEntry.symm i).succ)) +
      PowerSeries.X * PowerSeries.C (direction (chartEntry.symm i)))

def family (direction : Fin 4 → AdjoinRoot g) (p : Ring5 K) :
    Polynomial (PowerSeries (AdjoinRoot g)) :=
  (chartSplit p).map (familyCoeffs g direction)

theorem eval_family (direction : Fin 4 → AdjoinRoot g) (z : PowerSeries (AdjoinRoot g))
    (p : Ring5 K) : (family g direction p).eval z = aeval (path (value g) direction z) p := by
  let evaluate : Ring5 K →ₐ[K] PowerSeries (AdjoinRoot g) :=
    ((Polynomial.aeval z).restrictScalars K).comp
      ((Polynomial.mapAlgHom (familyCoeffs g direction)).comp (chartSplit (K:=K)).toAlgHom)
  have identical : evaluate = aeval (path (value g) direction z) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (family g direction (X 0)).eval z = _
      simp [family, chartSplit_root, path]
    · change (family g direction (X j.succ)).eval z = _
      simp [family, chartSplit_matrix, familyCoeffs, path]
  exact DFunLike.congr_fun identical p

theorem base_eval_family (direction : Fin 4 → AdjoinRoot g) (p : Ring5 K) :
    ((family g direction p).map PowerSeries.constantCoeff).eval (value g (X 0)) = value g p := by
  let z := PowerSeries.C (value g (X 0))
  have constantZ : PowerSeries.constantCoeff z = value g (X 0) := PowerSeries.constantCoeff_C _
  rw [← constantZ, Polynomial.eval_map_apply, eval_family]
  let constant : PowerSeries (AdjoinRoot g) →ₐ[K] AdjoinRoot g :=
    { __ := PowerSeries.constantCoeff
      commutes' r := by simp [PowerSeries.algebraMap_apply] }
  have identical : constant.comp (aeval (path (value g) direction z)) = value g := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [AlgHom.comp_apply, aeval_X]
      exact constantZ
    · simp [constant, path]
  exact DFunLike.congr_fun identical p

theorem base_slope_family (direction : Fin 4 → AdjoinRoot g) (p : Ring5 K) :
    baseSlope (family g direction p) (value g (X 0)) = value g (pderiv 0 p) := by
  have derivative : (family g direction p).derivative = family g direction (pderiv 0 p) := by
    simp only [family, Polynomial.derivative_map, chartSplit_derivative]
  rw [baseSlope, Polynomial.derivative_map, derivative, base_eval_family]

/-- Actual root motion along each formal chart direction with the
same generic point as center. -/
def motion (direction : Fin 4 → AdjoinRoot g) : PowerSeries (AdjoinRoot g) :=
  formalRoot (family g direction (equation g)) (value g (X 0))

theorem motion_center (direction : Fin 4 → AdjoinRoot g) :
    PowerSeries.constantCoeff (motion g direction) = value g (X 0) :=
  formalRoot_constant _ _

theorem motion_root (separable : g.Separable) (direction : Fin 4 → AdjoinRoot g) :
    aeval (path (value g) direction (motion g direction)) (equation g) = 0 := by
  rw [← eval_family]
  apply formalRoot_eval_zero
  · rw [base_eval_family]
    exact (equation_kernel g (Fact.out : Irreducible g).ne_zero _).2 dvd_rfl
  · rw [base_slope_family]
    exact equation_simple g separable

/-- The actual generic dominant point supplies the nonzero vector
in the manuscript's determinant jet, with no hypothesized root
path, principal kernel, or nonzero derivative. -/
theorem dominant_direction [CharZero K]
    (dominant : Function.Injective ((((value g).comp toChart).comp (rename pointIndex)) :
      MvPolynomial (Fin 3) K →ₐ[K] AdjoinRoot g)) :
    transverseDirection ![1, value g (X 0)] (rootFirstCoefficients (motion g)) ≠ 0 := by
  let : CharZero (FunctionField K) := Algebra.charZero_of_charZero K _
  have separable : g.Separable := (Fact.out : Irreducible g).separable
  exact actual_root_determinant_direction (value g) (equation g) (equation_ne_zero g)
    (equation_kernel g (Fact.out : Irreducible g).ne_zero) dominant (equation_simple g separable)
    (motion g) (motion_center g) (motion_root g separable)

end

end KiwiLean.R402.GenericChartRoot
