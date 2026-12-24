module

public import KiwiLean.R402.FiniteApolarRemainder
public import KiwiLean.R402.FixedEquationSpecialization
public import KiwiLean.R402.ChartJetFiltration

@[expose] public section

/-!
# R402: the actual chart trace in affine polynomial moments

Take the genuine complementary trace on U₀^(k-j) U₁^j. On the
principal chart open these moments evaluate the graph restriction
of a test, and a selected degree-b apolar relation kills its
complementary monomials. Both claims are polynomial identities on
the chart. This retains the projective degree b even when the
affine degree of the relation is smaller (a root at infinity).
-/

set_option autoImplicit false

namespace KiwiLean.R402.ActualChartMoments

open scoped BigOperators
open MvPolynomial Finset Module
open R401.ApolarTrace R401.ApolarAlgebra
open GrassmannianSquareZero ApolarChartFamily GraphBinaryRestriction PolynomialOpenSpan
open FixedSurfaceLineTrace FixedSurfaceLineQuotient
open FixedProjectiveEquation FixedEquationSpecialization GenericChartRoot
open ChartJetFiltration FiniteApolarRemainder R402.HyperplaneSequence

noncomputable section

variable {K : Type*} [Field K]

/-- No coefficient is dropped if the affine degree is at most D.
Each term is evaluated by the original homogeneous functional. -/
theorem moments_dehom {D k : ℕ} (G : H (Fin 2) K k →ₗ[K] K)
    (f : H (Fin 2) K k) (fits : (dehom f.val).natDegree ≤ D) :
    moments (fun j : Fin (D + 1) => G (homogeneousLift (Polynomial.X ^ j.val) k))
      (dehom f.val) = G f := by
  let p := dehom f.val
  let lift := homogeneousLiftLinear (K := K) k
  have expand : (∑ j : Fin (D + 1), p.coeff j.val • (Polynomial.X : Polynomial K) ^ j.val) = p := by
    calc
      _ = ∑ j ∈ Finset.range (D + 1), p.coeff j • (Polynomial.X : Polynomial K) ^ j :=
        Fin.sum_univ_eq_sum_range (fun j : ℕ => p.coeff j • (Polynomial.X : Polynomial K) ^ j) (D + 1)
      _ = p := by
        simpa only [Polynomial.smul_eq_C_mul] using
          (Polynomial.as_sum_range_C_mul_X_pow' p (show p.natDegree < D + 1 from Nat.lt_succ_of_le fits)).symm
  have recovered : lift p = f := Subtype.ext (homogeneousLift_dehom f)
  calc
    _ = ∑ j : Fin (D + 1), p.coeff j.val * G (lift (Polynomial.X ^ j.val)) := by
      rw [moments_apply]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    _ = G (lift (∑ j : Fin (D + 1), p.coeff j.val • (Polynomial.X : Polynomial K) ^ j.val)) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = G f := by rw [expand, recovered]

theorem projectiveRead_degree_le [Infinite K] {k : ℕ} (F : H ProjectiveVars K k) :
    (projectiveRead F.val).natDegree ≤ k := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  apply zero_of_vanish_on_principal_open _ (1 : ChartCoeffs K) one_ne_zero
  intro x _
  rw [← Polynomial.coeff_map,projectiveRead_specialize]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    ((dehom_degree_le_grade (restrictDegree x k F)).trans_lt hn)

variable {d : ℕ} {ι : Type*} [Fintype ι]

def chartMoments (top : H Vars K d →ₗ[K] K) (s D : ℕ) (e : Basis ι K (AlgebraOf top))
    (family : ι → ChartCoeffs K) (j : Fin (D + 1)) : ChartCoeffs K :=
  ambientTracePolynomial top s e family (includeDegree (d-s)
    (homogeneousLift (Polynomial.X ^ j.val) (d-s)))

theorem chartMoments_eval (top : H Vars K d →ₗ[K] K) (s D : ℕ) (e : Basis ι K (AlgebraOf top))
    (family : ι → ChartCoeffs K) (x : Chart → K) (j : Fin (D + 1)) :
    MvPolynomial.eval x (chartMoments top s D e family j) =
      binaryInverseForm top s (evaluatedVector e family x) (homogeneousLift (Polynomial.X ^ j.val) (d-s)) :=
  eval_ambientTracePolynomial top s e family x _

/-- Real graph trace recovered as a polynomial in the chart, not only
at the selected base and not only on constant binary tests. -/
theorem chart_trace_eq_moments [Infinite K] (top : H Vars K d →ₗ[K] K)
    (s D : ℕ) (e : Basis ι K (AlgebraOf top)) (family : ι → ChartCoeffs K)
    (opened : ChartCoeffs K) (openNe : opened ≠ 0)
    (kills : ∀ x : Chart → K, MvPolynomial.eval x opened ≠ 0 →
      ∀ j, evaluatedVector e family x * chartForms top (annihilatorForm x j) = 0)
    (F : H Vars K (d-s)) (fits : (projectiveRead F.val).natDegree ≤ D) :
    ambientTracePolynomial top s e family F =
      moments (chartMoments top s D e family) (projectiveRead F.val) := by
  apply sub_eq_zero.mp
  apply zero_of_vanish_on_principal_open _ opened openNe
  intro x hx
  rw [map_sub,sub_eq_zero,eval_ambientTracePolynomial,moments_changeCoeffs,projectiveRead_specialize]
  simp_rw [chartMoments_eval top s D e family x]
  have graph := DFunLike.congr_fun (inverse_form_factors top x (evaluatedVector e family x) (kills x hx)) F
  rw [graph]
  have comparison := projectiveRead_specialize F.val x
  have fit : (dehom (restrictToGraph x F.val)).natDegree ≤ D := by
    rw [← comparison]
    exact Polynomial.natDegree_map_le.trans fits
  exact (moments_dehom (binaryInverseForm top s (evaluatedVector e family x))
    (restrictDegree x (d-s) F) fit).symm

/-- The actual relation, with its honest affine degree and full
homogeneous degree b, annihilates all complementary monomials.
The identity is proved before choosing a formal chart direction. -/
theorem chart_relation_kills_moments [Infinite K] (top : H Vars K d →ₗ[K] K)
    (s D b : ℕ) (e : Basis ι K (AlgebraOf top)) (family : ι → ChartCoeffs K)
    (opened : ChartCoeffs K) (openNe : opened ≠ 0) (p : Polynomial (ChartCoeffs K))
    (bound : p.natDegree ≤ D) (inside : b ≤ d-s) (sameComplement : D - p.natDegree = d-s-b)
    (eqn : ∀ x : Chart → K, MvPolynomial.eval x opened ≠ 0 →
      ∃ Q : H (Fin 2) K b, Q.val ∈ apolarIdeal (binaryInverseForm top s (evaluatedVector e family x)) ∧
        dehom Q.val = p.map (MvPolynomial.eval x)) :
    ∀ j ≤ D - p.natDegree,
      moments (chartMoments top s D e family) (p * Polynomial.X ^ j) = 0 := by
  intro j hj
  apply zero_of_vanish_on_principal_open _ opened openNe
  intro x hx
  obtain ⟨Q,inApolar,readQ⟩ := eqn x hx
  let V := homogeneousLift ((Polynomial.X : Polynomial K) ^ j) (d-s-b)
  let test : H (Fin 2) K (d-s) := ⟨Q.val * V.val, by
    have grade := (show Q.val.IsHomogeneous b from Q.property).mul V.property
    rwa [Nat.add_sub_of_le inside] at grade⟩
  have degV : ((Polynomial.X : Polynomial K) ^ j).natDegree ≤ d-s-b := by
    rw [Polynomial.natDegree_X_pow, ← sameComplement]
    exact hj
  have affineTest : dehom test.val = p.map (MvPolynomial.eval x) * Polynomial.X ^ j := by
    change dehom (Q.val * V.val) = _
    rw [map_mul,readQ,dehom_homogeneousLift _ _ degV]
  have fits : (dehom test.val).natDegree ≤ D := by
    rw [affineTest]
    apply Polynomial.natDegree_mul_le.trans
    have mapDeg : (p.map (MvPolynomial.eval x)).natDegree ≤ p.natDegree := Polynomial.natDegree_map_le
    rw [Polynomial.natDegree_X_pow]
    omega
  let G := binaryInverseForm top s (evaluatedVector e family x)
  have vanishes : G test = 0 := (extendTop_at_top G test).symm.trans (inApolar V.val)
  rw [moments_changeCoeffs,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,← affineTest]
  simp_rw [chartMoments_eval top s D e family x]
  exact (moments_dehom G test fits).trans vanishes

end

end KiwiLean.R402.ActualChartMoments
