module

public import KiwiLean.R402.MixedJetLeadingTerm
public import KiwiLean.R402.PureJetDeterminantKernel

@[expose] public section

/-!
# R402 §4: substitute the actual Eq.(8) test on a formal graph line

The ambient variable W_j−A₀U_j becomes λ(AU)_j on A₀+λA.
This extracts λ^q from a homogeneous Q before taking t-derivatives.
At λ=0 all remaining factors freeze at the original graph and root.
-/

set_option autoImplicit false

open MvPolynomial Finset
open scoped BigOperators

namespace KiwiLean.R402.MixedJetChartSubstitution

open R401.ApolarTrace R401.ApolarAlgebra
open GrassmannianSquareZero ApolarChartFamily GraphBinaryRestriction TransverseSubstitution
open MixedJetDifferential MixedJetProjection MixedJetLeadingTerm PureJetDeterminantKernel

noncomputable section

variable {K : Type*} [Field K]

/-- The two binary coordinates of a finite support point with variable t. -/
def binaryLineVariables : Fin 2 → Test K := ![1, Polynomial.X]

def binaryLine : Binary K →ₐ[K] Test K := MvPolynomial.aeval binaryLineVariables

/-- Coordinates of (U,(A₀+λ A)U) with U=(1,t). Both t and λ remain formal. -/
def graphLineVariables (A₀ A : Chart → K) : Vars → Test K :=
  Sum.elim binaryLineVariables fun j =>
    ∑ i, Polynomial.C (PowerSeries.C (A₀ (j, i)) + PowerSeries.X * PowerSeries.C (A (j, i))) *
      binaryLineVariables i

def graphLine (A₀ A : Chart → K) : MvPolynomial Vars K →ₐ[K] Test K :=
  MvPolynomial.aeval (graphLineVariables A₀ A)

/-- The point of the frozen graph above the finite support root. -/
def frozenGraph (A₀ : Chart → K) (t₀ : K) : Vars → K :=
  Sum.elim (rootVector t₀) (fun j => ∑ i, A₀ (j, i) * rootVector t₀ i)

private theorem graphLine_includeBinary (A₀ A : Chart → K) (F : Binary K) :
    graphLine A₀ A (includeBinary F) = binaryLine F := by
  have eq : (graphLine A₀ A).comp includeBinary = binaryLine := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [graphLine, includeBinary, binaryLine, graphLineVariables]
  exact DFunLike.congr_fun eq F

private theorem graphLine_chartCutForm (A₀ A : Chart → K) (j : Fin 2) :
    graphLine A₀ A (chartCutForm A₀ j) =
      Polynomial.C (PowerSeries.X : Series K) * binaryLine (graphVariable A (Sum.inr j)) := by
  rw [chartCutForm_relation, map_sub, graphLine_includeBinary]
  simp [graphLine, graphLineVariables, graphVariable, binaryLine, graphMatrix, Fin.sum_univ_two,
    Polynomial.algebraMap_apply]
  ring

/-- Exact factor λ^q for the manuscript's centered homogeneous Q test over K[[λ]][t]. -/
theorem graphLine_centeredRight (A₀ A : Chart → K) {q : ℕ} {Q : Binary K}
    (degree : Q.IsHomogeneous q) :
    graphLine A₀ A (centeredRight A₀ Q) =
      Polynomial.C ((PowerSeries.X : Series K) ^ q) * binaryLine (rightSubstitute A Q) := by
  rw [centeredRight, MvPolynomial.comp_aeval_apply]
  simp_rw [graphLine_chartCutForm]
  rw [aeval_scale_homogeneous degree, map_pow]
  congr 1
  rw [rightSubstitute, MvPolynomial.comp_aeval_apply]

/-- Freezing λ first gives exactly evaluation at (U,A₀U), even if t was a moving root. -/
theorem constantCoeff_graphLine (A₀ A : Chart → K) (z : Series K) (F : MvPolynomial Vars K) :
    ((graphLine A₀ A F).eval z).constantCoeff = MvPolynomial.eval (frozenGraph A₀ z.constantCoeff) F := by
  let evalThenFreeze := PowerSeries.constantCoeff.comp
    ((Polynomial.evalRingHom z).comp (graphLine A₀ A).toRingHom)
  have eq : evalThenFreeze = MvPolynomial.eval (frozenGraph A₀ z.constantCoeff) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [evalThenFreeze, graphLine, Polynomial.algebraMap_apply]
    · intro i
      cases i
      · rename_i j
        fin_cases j <;>
          simp [evalThenFreeze, graphLine, graphLineVariables, frozenGraph, rootVector, binaryLineVariables]
      · rename_i j
        simp [evalThenFreeze, graphLine, graphLineVariables, frozenGraph,
          binaryLineVariables, Fin.sum_univ_two, rootVector]
  exact DFunLike.congr_fun eq F

theorem constantCoeff_binaryLine (z : Series K) (F : Binary K) :
    ((binaryLine F).eval z).constantCoeff = MvPolynomial.eval (rootVector z.constantCoeff) F := by
  let evalThenFreeze := PowerSeries.constantCoeff.comp
    ((Polynomial.evalRingHom z).comp (binaryLine (K := K)).toRingHom)
  have eq : evalThenFreeze = MvPolynomial.eval (rootVector z.constantCoeff) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [evalThenFreeze, binaryLine, Polynomial.algebraMap_apply]
    · intro j
      fin_cases j <;> simp [evalThenFreeze, binaryLine, rootVector, binaryLineVariables]
  exact DFunLike.congr_fun eq F

/-- The exact ambient Eq.(8) test in centered chart coordinates, with root multiplicity m_i+1. -/
def mixedAmbientTest {s : ℕ} (A₀ : Chart → K) (t : Fin s → K) (m : Fin s → ℕ) (r : ℕ)
    (H₀ Q : Binary K) (P : MvPolynomial Vars K) : MvPolynomial Vars K :=
  includeBinary H₀ * centeredRight A₀ Q * P *
    ∏ i, (X (Sum.inl (1 : Fin 2)) - C (t i) * X (Sum.inl (0 : Fin 2))) ^ (r + m i)

theorem mixedAmbientTest_homogeneous {s h q degP : ℕ}
    (A₀ : Chart → K) (t : Fin s → K) (m : Fin s → ℕ) (r : ℕ)
    {H₀ Q : Binary K} {P : MvPolynomial Vars K}
    (hH : H₀.IsHomogeneous h) (hQ : Q.IsHomogeneous q) (hP : P.IsHomogeneous degP) :
    (mixedAmbientTest A₀ t m r H₀ Q P).IsHomogeneous (h + q + degP + ∑ i, (r + m i)) := by
  have H_grade : (includeBinary H₀).IsHomogeneous h := hH.rename_isHomogeneous
  have Q_grade : (centeredRight A₀ Q).IsHomogeneous q := by
    simpa only [centeredRight, one_mul] using hQ.aeval _
      (fun j => (chartCutForm A₀ j).property)
  have factor_grade (i : Fin s) :
      (X (Sum.inl (1 : Fin 2)) - C (t i) * X (Sum.inl (0 : Fin 2)) :
        MvPolynomial Vars K).IsHomogeneous 1 :=
    (isHomogeneous_X K _).sub (isHomogeneous_C_mul_X _ _)
  exact ((H_grade.mul Q_grade).mul hP).mul
    (IsHomogeneous.prod _ _ _ fun i _ => by simpa only [one_mul] using (factor_grade i).pow (r + m i))

private theorem graphLine_ambientRootFactor (A₀ A : Chart → K) (t₀ : K) :
    graphLine A₀ A (X (Sum.inl (1 : Fin 2)) - C t₀ * X (Sum.inl (0 : Fin 2))) =
      Polynomial.X - Polynomial.C (PowerSeries.C t₀) := by
  simp [graphLine, graphLineVariables, binaryLineVariables, Polynomial.algebraMap_apply]

/-- Actual substitution of the ambient test extracts λ^q and separates the chosen root's
power from those belonging to the other dominant points. -/
theorem graphLine_mixedAmbientTest {s q : ℕ} (A₀ A : Chart → K) (t : Fin s → K)
    (m : Fin s → ℕ) (r : ℕ) (j : Fin s) (H₀ : Binary K) {Q : Binary K} (degree : Q.IsHomogeneous q)
    (P : MvPolynomial Vars K) :
    graphLine A₀ A (mixedAmbientTest A₀ t m r H₀ Q P) =
      Polynomial.C ((PowerSeries.X : Series K) ^ q) *
        ((binaryLine H₀ * binaryLine (rightSubstitute A Q) * graphLine A₀ A P *
          otherRootFactors t m r j) * (Polynomial.X - Polynomial.C (PowerSeries.C (t j))) ^ (r + m j)) := by
  simp only [mixedAmbientTest, map_mul, graphLine_includeBinary,
    graphLine_centeredRight A₀ A degree, map_prod, map_pow, graphLine_ambientRootFactor]
  rw [← Finset.prod_erase_mul _ _ (mem_univ j)]
  unfold otherRootFactors
  ring

/-- Apply one whole Hermite summand after restriction of an actual ambient polynomial. -/
def formalHermiteChart (A₀ A : Chart → K) (z : Series K) (m : ℕ)
    (c : Fin (m + 1) → Series K) (F : MvPolynomial Vars K) : Series K :=
  ∑ h, c h * derivativeAt h.val (graphLine A₀ A F) z

theorem formalHermite_mixedAmbientTest_eq_oneRootJet {s q : ℕ} (A₀ A : Chart → K) (t : Fin s → K)
    (m : Fin s → ℕ) (r : ℕ) (j : Fin s) (H₀ : Binary K) {Q : Binary K} (degree : Q.IsHomogeneous q)
    (P : MvPolynomial Vars K) (z : Series K) (c : Fin (m j + 1) → Series K) :
    formalHermiteChart A₀ A z (m j) c (mixedAmbientTest A₀ t m r H₀ Q P) =
      oneRootJet q r (m j) (t j) z c
        (binaryLine H₀ * binaryLine (rightSubstitute A Q) * graphLine A₀ A P *
          otherRootFactors t m r j) := by
  rw [formalHermiteChart, oneRootJet, mul_sum]
  apply sum_congr rfl
  intro h _
  rw [graphLine_mixedAmbientTest A₀ A t m r j H₀ degree P]
  simp only [derivativeAt, Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  ac_rfl

/-- The exact Eq.(9) one-root coefficient for the literal ambient Eq.(8) test, not only a
local root-factor model. The coefficient of λ in z is still a supplied geometric readout. -/
theorem mixedAmbientTest_oneRoot_leading {s q : ℕ} (A₀ A : Chart → K) (t : Fin s → K)
    (m : Fin s → ℕ) (r : ℕ) (j : Fin s) (H₀ : Binary K) {Q : Binary K} (degree : Q.IsHomogeneous q)
    (P : MvPolynomial Vars K) (z : Series K) (center : z.constantCoeff = t j)
    (c : Fin (m j + 1) → Series K) :
    let jet := formalHermiteChart A₀ A z (m j) c (mixedAmbientTest A₀ t m r H₀ Q P)
    (∀ i < q + r, PowerSeries.coeff i jet = 0) ∧
      PowerSeries.coeff (q + r) jet =
        rootAmplitude t m r j (c (Fin.last (m j))).constantCoeff (MvPolynomial.eval (frozenGraph A₀ (t j)) P) *
          MvPolynomial.eval (rootVector (t j)) H₀ * MvPolynomial.eval A (pullback (rootVector (t j)) Q) *
          (PowerSeries.coeff 1 z) ^ r := by
  dsimp only
  rw [formalHermite_mixedAmbientTest_eq_oneRootJet A₀ A t m r j H₀ degree P z c]
  refine ⟨(oneRootJet_leading q r (m j) (t j) z center c _).1, ?_⟩
  rw [oneRootJet_eq9 t m q r j z center c, constantCoeff_graphLine, constantCoeff_binaryLine,
    constantCoeff_binaryLine, center, eval_rightSubstitute_eq_eval_pullback]


/-- A supplied moving surface-root factor to full multiplicity kills the actual whole
Hermite summand, with no derivative surviving. -/
theorem formalHermiteChart_eq_zero_of_dvd (A₀ A : Chart → K) (z : Series K) (m : ℕ)
    (c : Fin (m + 1) → Series K) (F : MvPolynomial Vars K)
    (factor : (Polynomial.X - Polynomial.C z) ^ (m + 1) ∣ graphLine A₀ A F) :
    formalHermiteChart A₀ A z m c F = 0 := by
  obtain ⟨G, h⟩ := factor
  rw [formalHermiteChart, h, mul_comm]
  refine sum_eq_zero fun i _ => ?_
  exact mul_eq_zero_of_right _ (surface_derivativeAt_eq_zero z G i.isLt)

def dominantHermiteChart {s : ℕ} (A₀ A : Chart → K) (m : Fin s → ℕ)
    (z : Fin s → Series K) (c : ∀ j, Fin (m j + 1) → Series K) (F : MvPolynomial Vars K) :
    Series K :=
  ∑ j, formalHermiteChart A₀ A (z j) (m j) (c j) F

/-- The frozen amplitude in the actual graph chart. It depends on the highest Hermite
weight at λ=0 and the frozen surface value, not on H or Q. -/
def chartAmplitudes {s : ℕ} (A₀ : Chart → K) (t : Fin s → K) (m : Fin s → ℕ) (r : ℕ)
    (c : ∀ j, Fin (m j + 1) → Series K) (P : MvPolynomial Vars K) : Fin s → K :=
  fun j => rootAmplitude t m r j (c j (Fin.last (m j))).constantCoeff
    (MvPolynomial.eval (frozenGraph A₀ (t j)) P)

theorem chartAmplitudes_ne_zero [CharZero K] {s : ℕ} (A₀ : Chart → K) (t : Fin s → K)
    (m : Fin s → ℕ) (r : ℕ) (c : ∀ j, Fin (m j + 1) → Series K) (P : MvPolynomial Vars K)
    (distinct : Function.Injective t) (top : ∀ j, (c j (Fin.last (m j))).constantCoeff ≠ 0)
    (offSurface : ∀ j, MvPolynomial.eval (frozenGraph A₀ (t j)) P ≠ 0) :
    ∀ j, chartAmplitudes A₀ t m r c P j ≠ 0 :=
  fun j => rootAmplitude_ne_zero distinct m r j (top j) (offSurface j)

/-- The complete dominant-root sum of the actual Eq.(8) test reads as the same Eq.(9)
polynomial used by Equation (10). The root centers and their first-order motions are
supplied. No claim that this formal chart functional equals the global trace is made. -/
theorem mixedAmbientTest_dominant_leading {s d l : ℕ} (A₀ A : Chart → K) (t : Fin s → K)
    (m : Fin s → ℕ) (r : ℕ) (H₀ : Grade K d) (Q : Grade K (l + r)) (P : MvPolynomial Vars K)
    (z : Fin s → Series K) (centers : ∀ j, (z j).constantCoeff = t j)
    (c : ∀ j, Fin (m j + 1) → Series K)
    (forms : Fin s → Fin 2 × Fin 2 → K)
    (motion : ∀ j, PowerSeries.coeff 1 (z j) = MvPolynomial.eval A (matrixLinear (forms j))) :
    let jet := dominantHermiteChart A₀ A m z c (mixedAmbientTest A₀ t m r H₀ Q P)
    (∀ i < l + r + r, PowerSeries.coeff i jet = 0) ∧
      PowerSeries.coeff (l + r + r) jet =
        MvPolynomial.eval A (mixedJet t (chartAmplitudes A₀ t m r c P) forms r H₀ Q) := by
  dsimp only
  constructor
  · intro i lower
    rw [dominantHermiteChart, map_sum]
    exact sum_eq_zero fun j _ =>
      (mixedAmbientTest_oneRoot_leading A₀ A t m r j H₀ Q.property P (z j) (centers j) (c j)).1 i lower
  · rw [dominantHermiteChart, mixedJet, map_sum, map_sum]
    apply sum_congr rfl
    intro j _
    rw [(mixedAmbientTest_oneRoot_leading A₀ A t m r j H₀ Q.property P
      (z j) (centers j) (c j)).2, motion j]
    simp only [smul_eq_C_mul, map_mul, eval_C, map_pow, chartAmplitudes]
    ac_rfl

end

end KiwiLean.R402.MixedJetChartSubstitution
