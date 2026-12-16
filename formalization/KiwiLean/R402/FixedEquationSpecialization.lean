module

public import KiwiLean.R402.FixedProjectiveEquation
public import KiwiLean.R402.FixedSurfaceLineQuotient
public import KiwiLean.R402.GraphBinaryRestriction

@[expose] public section

/-!
# R402 §5: specialize the actual fixed equation on a genuine chart open

We do not evaluate an arbitrary rational function at a point. Instead
we cross-multiply the leading coefficients in the polynomial chart
ring, and specialize that exact identity. Where both leading
coefficients survive, actual homogeneous binary restrictions are
nonzero proportional forms of the original degree.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedEquationSpecialization

open MvPolynomial
open GrassmannianSquareZero GraphBinaryRestriction GenericChartRoot DominantRootDifferential
open FixedRootGraphDegree FixedProjectiveEquation GenericPoweredFactors
open FixedSurfaceLineTrace FixedSurfaceLineQuotient R401.ApolarTrace
open scoped Polynomial

noncomputable section

variable {K : Type*} [Field K]

abbrev FractionPolynomial (K : Type*) [Field K] := (FunctionField K)[X]

def toFraction (p : (ChartCoeffs K)[X]) : FractionPolynomial K :=
  p.map (algebraMap (ChartCoeffs K) (FunctionField K))

def monicFraction (p : (ChartCoeffs K)[X]) : FractionPolynomial K :=
  Polynomial.C (toFraction p).leadingCoeff⁻¹ * toFraction p

theorem toFraction_injective : Function.Injective (toFraction (K := K)) :=
  Polynomial.map_injective _ (IsFractionRing.injective _ _)

theorem monicFraction_monic {p : (ChartCoeffs K)[X]} (p_ne : p ≠ 0) : (monicFraction p).Monic := by
  have nz := Polynomial.leadingCoeff_ne_zero.mpr
    (show toFraction p ≠ 0 from by
      simpa only [toFraction, Polynomial.map_zero] using toFraction_injective.ne p_ne)
  rw [monicFraction, Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    inv_mul_cancel₀ nz]

theorem monicFraction_degree {p : (ChartCoeffs K)[X]} (p_ne : p ≠ 0) :
    (monicFraction p).natDegree = p.natDegree := by
  have nz := Polynomial.leadingCoeff_ne_zero.mpr
    (show toFraction p ≠ 0 from by
      simpa only [toFraction, Polynomial.map_zero] using toFraction_injective.ne p_ne)
  rw [monicFraction, Polynomial.natDegree_C_mul (inv_ne_zero nz), toFraction,
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _)]

/-- Carry an identity from the actual fraction field back to the
polynomial chart, without evaluating any fraction. -/
theorem cross_multiply {p q : (ChartCoeffs K)[X]} {c : FunctionField K}
    (proportional : toFraction q = Polynomial.C c * toFraction p) :
    Polynomial.C p.leadingCoeff * q = Polynomial.C q.leadingCoeff * p := by
  have leading := congrArg Polynomial.leadingCoeff proportional
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at leading
  change (q.map _).leadingCoeff = c * (p.map _).leadingCoeff at leading
  rw [Polynomial.leadingCoeff_map_of_injective (IsFractionRing.injective _ _),
    Polynomial.leadingCoeff_map_of_injective (IsFractionRing.injective _ _)] at leading
  apply Polynomial.map_injective (algebraMap (ChartCoeffs K) (FunctionField K))
    (IsFractionRing.injective _ _)
  simp only [Polynomial.map_mul, Polynomial.map_C]
  change Polynomial.C (algebraMap (ChartCoeffs K) (FunctionField K) p.leadingCoeff) * toFraction q =
    Polynomial.C (algebraMap (ChartCoeffs K) (FunctionField K) q.leadingCoeff) * toFraction p
  rw [proportional, ← mul_assoc, ← Polynomial.C_mul, mul_comm _ c, ← leading]

/-- The polynomial coefficient identity for the genuine projective
equation, derived from all irreducible factors being non-dominant. -/
theorem exists_fixed_chart_equation {p : (ChartCoeffs K)[X]} (p_ne : p ≠ 0)
    (nonDominant : ∀ i : ↥(factorSupport (monicFraction p)),
      ¬ Function.Injective (((value i.val).comp toChart).comp (rename pointIndex))) :
    ∃ P : H ProjectiveVars K p.natDegree, P.val ≠ 0 ∧
      (projectiveRead P.val).natDegree = p.natDegree ∧
      Polynomial.C p.leadingCoeff * projectiveRead P.val =
        Polynomial.C (projectiveRead P.val).leadingCoeff * p := by
  obtain ⟨P₀, nz, c, cn, comp⟩ := exists_fixed_projective_equation (monicFraction p)
    (monicFraction_monic p_ne) nonDominant
  let P : H ProjectiveVars K p.natDegree := ⟨P₀.val, monicFraction_degree p_ne ▸ P₀.property⟩
  have proportional : toFraction (projectiveRead P.val) =
      Polynomial.C (c * (toFraction p).leadingCoeff⁻¹) * toFraction p := by
    change fieldProjectiveRead P₀.val = _
    rw [comp, monicFraction, Polynomial.C_mul, mul_assoc]
  have pLc : (toFraction p).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
    (show toFraction p ≠ 0 from by
      simpa only [toFraction, Polynomial.map_zero] using toFraction_injective.ne p_ne)
  have deg := congrArg Polynomial.natDegree proportional
  rw [Polynomial.natDegree_C_mul (mul_ne_zero cn (inv_ne_zero pLc)), toFraction, toFraction,
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _)] at deg
  exact ⟨P, nz, deg, cross_multiply proportional⟩

/-- The generic read agrees on each actual chart point with restricting
the homogeneous form to its graph, then taking [1:t]. -/
theorem projectiveRead_specialize (F : MvPolynomial ProjectiveVars K) (x : Chart → K) :
    (projectiveRead F).map (MvPolynomial.eval x) = dehom (restrictToGraph x F) := by
  let specialize : (ChartCoeffs K)[X] →ₐ[K] K[X] := Polynomial.mapAlgHom (MvPolynomial.aeval x)
  have eq : specialize.comp (projectiveRead (K := K)) = dehom.comp (restrictToGraph x) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | inl i =>
      fin_cases i <;> simp [specialize, projectiveRead, projectiveCoordinate, restrictToGraph,
        graphVariable, dehom]
    | inr i =>
      have a0 : chartEntry 0 = (0, 0) := by decide
      have a1 : chartEntry 1 = (1, 0) := by decide
      have a2 : chartEntry 2 = (0, 1) := by decide
      have a3 : chartEntry 3 = (1, 1) := by decide
      fin_cases i
      · simp [specialize, projectiveRead, projectiveCoordinate, restrictToGraph, graphVariable,
          graphCoordinate, graphMatrix, dehom, Fin.sum_univ_two, a0, a2, add_comm]
      · simp [specialize, projectiveRead, projectiveCoordinate, restrictToGraph, graphVariable,
          graphCoordinate, graphMatrix, dehom, Fin.sum_univ_two, a1, a3, add_comm]
  exact DFunLike.congr_fun eq F

theorem specialized_proportional {p q : (ChartCoeffs K)[X]} (x : Chart → K)
    (cross : Polynomial.C p.leadingCoeff * q = Polynomial.C q.leadingCoeff * p)
    (pOpen : MvPolynomial.eval x p.leadingCoeff ≠ 0) (qOpen : MvPolynomial.eval x q.leadingCoeff ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ q.map (MvPolynomial.eval x) = Polynomial.C a * p.map (MvPolynomial.eval x) := by
  have specialized := congrArg (Polynomial.map (MvPolynomial.eval x)) cross
  simp only [Polynomial.map_mul, Polynomial.map_C] at specialized
  let a := (MvPolynomial.eval x p.leadingCoeff)⁻¹ * MvPolynomial.eval x q.leadingCoeff
  refine ⟨a, mul_ne_zero (inv_ne_zero pOpen) qOpen, ?_⟩
  have scaled := congrArg (fun z : K[X] => Polynomial.C (MvPolynomial.eval x p.leadingCoeff)⁻¹ * z) specialized
  simpa only [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ pOpen, Polynomial.C_1, one_mul, a] using scaled

/-- Move the actual fixed form to the chosen chart's binary apolar
line, provided both genuine leading coefficients remain nonzero. -/
theorem graph_restriction_proportional {b : ℕ} (P : H ProjectiveVars K b)
    (p : (ChartCoeffs K)[X]) (x : Chart → K) (binary : H (Fin 2) K b)
    (exactBinary : dehom binary.val = p.map (MvPolynomial.eval x))
    (cross : Polynomial.C p.leadingCoeff * projectiveRead P.val =
      Polynomial.C (projectiveRead P.val).leadingCoeff * p)
    (pOpen : MvPolynomial.eval x p.leadingCoeff ≠ 0)
    (POpen : MvPolynomial.eval x (projectiveRead P.val).leadingCoeff ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ restrictDegree x b P = a • binary := by
  obtain ⟨a, an, eq⟩ := specialized_proportional x cross pOpen POpen
  rw [projectiveRead_specialize, ← exactBinary] at eq
  refine ⟨a, an, dehom_injective_grade b ?_⟩
  change dehom (restrictToGraph x P.val) = dehom (a • binary.val)
  rw [map_smul, Algebra.smul_def, Polynomial.algebraMap_eq, eq]

/-- One explicit nonzero polynomial shrinks any prior chart open so
both actual leading coefficients survive and every binary specialization
has the fixed form as its original-degree proportional representative. -/
theorem exists_fixed_chart_open {p : (ChartCoeffs K)[X]} (p_ne : p ≠ 0)
    (positiveDegree : 0 < p.natDegree) (prior : ChartCoeffs K) (prior_ne : prior ≠ 0)
    (nonDominant : ∀ i : ↥(factorSupport (monicFraction p)),
      ¬ Function.Injective (((value i.val).comp toChart).comp (rename pointIndex))) :
    ∃ (P : H ProjectiveVars K p.natDegree) (opened : ChartCoeffs K), P.val ≠ 0 ∧ opened ≠ 0 ∧
      ∀ x : Chart → K, MvPolynomial.eval x opened ≠ 0 →
        MvPolynomial.eval x prior ≠ 0 ∧ MvPolynomial.eval x p.leadingCoeff ≠ 0 ∧
        ∀ U : H (Fin 2) K p.natDegree, dehom U.val = p.map (MvPolynomial.eval x) →
          ∃ a : K, a ≠ 0 ∧ restrictDegree x p.natDegree P = a • U := by
  obtain ⟨P, P_ne, degree, cross⟩ := exists_fixed_chart_equation p_ne nonDominant
  have P_read_ne : projectiveRead P.val ≠ 0 := by
    intro zero
    simp [zero] at degree
    omega
  let opened := prior * p.leadingCoeff * (projectiveRead P.val).leadingCoeff
  have open_ne : opened ≠ 0 := mul_ne_zero
    (mul_ne_zero prior_ne (Polynomial.leadingCoeff_ne_zero.mpr p_ne))
    (Polynomial.leadingCoeff_ne_zero.mpr P_read_ne)
  refine ⟨P, opened, P_ne, open_ne, fun x hx => ?_⟩
  have values : MvPolynomial.eval x prior * MvPolynomial.eval x p.leadingCoeff *
      MvPolynomial.eval x (projectiveRead P.val).leadingCoeff ≠ 0 := by
    simpa only [opened, map_mul] using hx
  have before := left_ne_zero_of_mul values
  have known := right_ne_zero_of_mul before
  exact ⟨left_ne_zero_of_mul before, known, fun U hU =>
    graph_restriction_proportional P p x U hU cross known (right_ne_zero_of_mul values)⟩

end

end KiwiLean.R402.FixedEquationSpecialization
