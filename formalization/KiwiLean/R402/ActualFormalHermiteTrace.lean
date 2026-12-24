module

public import KiwiLean.R402.ActualChartMoments
public import KiwiLean.R402.FormalHermiteWeights
public import KiwiLean.R402.DominantFixedFactor

@[expose] public section

/-!
# R402 (7): the actual formal Hermite expansion of the chart trace

The selected binary equation annihilates actual chart moments.
Pass to each formal line and cancel only its nonzero leading
scalar. Reducing a test of the permitted affine degree by the
monic root product preserves that trace. Interpolate in K[[λ]],
then specialize at λ=0 to obtain the very same closed weights.
The allowed affine degree accounts for any original infinity part.
-/

set_option autoImplicit false

namespace KiwiLean.R402.ActualFormalHermiteTrace

open scoped BigOperators
open MvPolynomial Module
open R401.ApolarTrace R401.ApolarAlgebra
open GrassmannianSquareZero ApolarChartFamily GraphBinaryRestriction PolynomialOpenSpan
open FixedSurfaceLineTrace FixedProjectiveEquation GenericChartRoot
open ChartJetFiltration TransverseCoefficients ActualChartMoments LocalizedFormalChart
open FormalHermiteInterpolation FormalHermiteWeights FiniteApolarRemainder
open MixedJetChartSubstitution DominantFixedFactor

noncomputable section

variable {K : Type*} [Field K]

theorem chartFormalLine_eq_coe (base A : Chart → K) (v : ChartCoeffs K) :
    chartFormalLine base A v = (↑(linePolynomial base A v) : PowerSeries K) := by
  let L : Polynomial K →ₐ[K] PowerSeries K := Polynomial.coeToPowerSeries.algHom K
  have same : chartFormalLine base A = L.comp (linePolynomial base A) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [chartFormalLine, linePolynomial, AlgHom.comp_apply, MvPolynomial.aeval_X,
      L, Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self, PowerSeries.map_id,
      id_eq, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  simpa [L] using DFunLike.congr_fun same v

variable [CharZero K] {d : ℕ} {ι I : Type*} [Fintype ι] [Fintype I]

/-- The finite-root trace is derived from the true chart family.
No prospective rank bound or frozen-weight hypothesis is needed.
The only local inputs are the actual powered factorization and
constant terms of its already identified formal roots. -/
theorem actual_formal_expansion (top : H Vars K d →ₗ[K] K)
    (s D b : ℕ) (e : Basis ι K (AlgebraOf top)) (family : ι → ChartCoeffs K)
    (opened : ChartCoeffs K) (openNe : opened ≠ 0)
    (kills : ∀ x : Chart → K, MvPolynomial.eval x opened ≠ 0 →
      ∀ j, evaluatedVector e family x * chartForms top (annihilatorForm x j) = 0)
    (p : Polynomial (ChartCoeffs K)) (fit : p.natDegree ≤ D) (inside : b ≤ d-s)
    (sameComplement : D - p.natDegree = d-s-b)
    (eqn : ∀ x : Chart → K, MvPolynomial.eval x opened ≠ 0 →
      ∃ Q : H (Fin 2) K b, Q.val ∈ apolarIdeal (binaryInverseForm top s (evaluatedVector e family x)) ∧
        dehom Q.val = p.map (MvPolynomial.eval x))
    (base : Chart → K) (lead : MvPolynomial.eval base p.leadingCoeff ≠ 0)
    (z : (Chart → K) → I → PowerSeries K) (t : I → K) (m : I → ℕ)
    (distinct : Function.Injective t) (centers : ∀ A i, (z A i).constantCoeff = t i)
    (split : ∀ A, p.map (chartFormalLine base A).toRingHom =
      Polynomial.C (chartFormalLine base A p.leadingCoeff) * product (z A) m) :
    ∃ (w : (Chart → K) → (i : I) → Fin (m i) → PowerSeries K)
      (w₀ : (i : I) → Fin (m i) → K),
      (∀ A (F : H Vars K (d-s)), (projectiveRead F.val).natDegree ≤ D →
        (↑(linePolynomial base A (ambientTracePolynomial top s e family F)) : PowerSeries K) =
          ∑ i, ∑ j : Fin (m i), w A i j *
            ((Polynomial.derivative^[j.val]) (graphLine base A F.val)).eval (z A i)) ∧
      (∀ f : H (Fin 2) K (d-s), (dehom f.val).natDegree ≤ D →
        binaryInverseForm top s (evaluatedVector e family base) f =
          ∑ i, ∑ j : Fin (m i), w₀ i j * ((Polynomial.derivative^[j.val]) (dehom f.val)).eval (t i)) ∧
      ∀ A i j, (w A i j).constantCoeff = w₀ i j := by
  classical
  let mk := chartMoments top s D e family
  let a (A : Chart → K) : Fin (D+1) → PowerSeries K := fun j => chartFormalLine base A (mk j)
  let a₀ : Fin (D+1) → K := fun j => MvPolynomial.eval base (mk j)
  let P (A : Chart → K) := product (z A) m
  let P₀ := product t m
  have coeffFreeze (A : Chart → K) (j : Fin (D+1)) :
      (a A j).constantCoeff = a₀ j := constant_chartFormalLine base A (mk j)
  have reflects (A : Chart → K) :
      (P A).map (PowerSeries.constantCoeff (R := K)) = P₀ := by
    rw [show P A = product (z A) m from rfl,constantCoeff_product]
    exact congrArg (fun tt => product tt m) (funext (centers A))
  have lc (A : Chart → K) : chartFormalLine base A p.leadingCoeff ≠ 0 := by
    have c : (chartFormalLine base A p.leadingCoeff).constantCoeff ≠ 0 :=
      (constant_chartFormalLine base A p.leadingCoeff).symm ▸ lead
    exact (PowerSeries.isUnit_iff_constantCoeff.mpr c.isUnit).ne_zero
  have degree (A : Chart → K) : (P A).natDegree = p.natDegree := by
    have deg := congrArg Polynomial.natDegree (split A)
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (lc A),
      Polynomial.natDegree_C_mul (lc A)] at deg
    exact deg.symm
  let zeroDir : Chart → K := fun _ => 0
  have degree₀ : P₀.natDegree = p.natDegree := by
    rw [← reflects zeroDir, (product_monic (z zeroDir) m).natDegree_map]
    exact degree zeroDir
  have allRelations := chart_relation_kills_moments top s D b e family opened openNe p
    fit inside sameComplement eqn
  have formalRelations (A : Chart → K) j (hj : j ≤ D - p.natDegree) :
      moments (a A) (P A * Polynomial.X ^ j) = 0 := by
    have read := moments_changeCoeffs (chartFormalLine base A).toRingHom mk (p * Polynomial.X ^ j)
    rw [allRelations j hj,map_zero, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      split A, mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul] at read
    exact (mul_eq_zero.mp read.symm).resolve_left (lc A)
  have baseRelations j (hj : j ≤ D - p.natDegree) :
      moments a₀ (P₀ * Polynomial.X ^ j) = 0 := by
    have eq := moments_changeCoeffs (PowerSeries.constantCoeff (R := K)) (a zeroDir)
      (P zeroDir * Polynomial.X ^ j)
    rw [formalRelations zeroDir j hj,map_zero, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, reflects zeroDir] at eq
    simpa only [coeffFreeze] using eq.symm
  let F (A : Chart → K) := remainderTrace (a A) (P A)
  let F₀ := remainderTrace a₀ P₀
  have reduction (A : Chart → K) (g : Polynomial (PowerSeries K)) :
      (F A g).constantCoeff = F₀ (g.map (PowerSeries.constantCoeff (R := K))) := by
    have baseMap := remainderTrace_changeCoeffs (PowerSeries.constantCoeff (R := K)) (a A) (P A)
      (product_monic (z A) m) g
    simpa only [F,F₀,coeffFreeze,reflects] using baseMap
  have vanishes (A : Chart → K) (g : Polynomial (PowerSeries K)) (dvd : P A ∣ g) : F A g = 0 :=
    remainderTrace_dvd_eq_zero (a A) (P A) (product_monic (z A) m) g dvd
  have vanishes₀ (g : Polynomial K) (dvd : P₀ ∣ g) : F₀ g = 0 :=
    remainderTrace_dvd_eq_zero a₀ P₀ (product_monic t m) g dvd
  obtain ⟨w,w₀,expand,expand₀,frozen⟩ :=
    uniform_derivative_weights t distinct z m centers F F₀ vanishes vanishes₀ reduction
  refine ⟨w,w₀,?_,?_,frozen⟩
  · intro A test fits
    have same := chart_trace_eq_moments top s D e family opened openNe kills test fits
    have read := moments_changeCoeffs (chartFormalLine base A).toRingHom mk (projectiveRead test.val)
    rw [← same, ← graphLine_projectiveRead] at read
    change chartFormalLine base A (ambientTracePolynomial top s e family test) =
      moments (a A) (graphLine base A test.val) at read
    rw [chartFormalLine_eq_coe] at read
    have within : (graphLine base A test.val).natDegree ≤ D := by
      rw [graphLine_projectiveRead]
      exact Polynomial.natDegree_map_le.trans fits
    exact read.trans ((remainderTrace_recovers (a A) (P A) (product_monic (z A) m)
      (degree A) (formalRelations A) _ within).symm.trans (expand A _))
  · intro f within
    have reads := moments_dehom (binaryInverseForm top s (evaluatedVector e family base)) f within
    have aEq : a₀ = fun j => binaryInverseForm top s (evaluatedVector e family base)
        (homogeneousLift (Polynomial.X ^ j.val) (d-s)) :=
      funext (chartMoments_eval top s D e family base)
    rw [← aEq] at reads
    exact reads.symm.trans ((remainderTrace_recovers a₀ P₀ (product_monic t m)
      degree₀ baseRelations _ within).symm.trans (expand₀ _))

end

end KiwiLean.R402.ActualFormalHermiteTrace
