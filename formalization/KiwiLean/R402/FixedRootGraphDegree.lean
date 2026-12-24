module

public import KiwiLean.R402.FixedRootPointEquation
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

@[expose] public section

/-!
# R402 §3: graph substitution preserves the degree of fixed point equations

The leading t-coefficient of one point monomial is the corresponding
monomial in the two free graph slopes. Among terms of the highest
total degree, those slope exponents determine the original monomial;
no two such terms cancel. Thus a fixed affine point equation and its
ordinary generic root polynomial have the same degree.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedRootGraphDegree

open MvPolynomial Finset
open DominantRootDifferential GenericChartRoot FixedRootPointEquation GrassmannianSquareZero
open scoped Polynomial BigOperators

noncomputable section

variable {K : Type*} [Field K]

/-- In column-first order these are t, A₁₁+A₁₂t, A₂₁+A₂₂t. -/
def graphCoordinate : Fin 3 → (ChartCoeffs K)[X] :=
  ![Polynomial.X,
    Polynomial.C (MvPolynomial.X (chartEntry 2)) * Polynomial.X + Polynomial.C (MvPolynomial.X (chartEntry 0)),
    Polynomial.C (MvPolynomial.X (chartEntry 3)) * Polynomial.X + Polynomial.C (MvPolynomial.X (chartEntry 1))]

theorem graphPointPolynomial_eq_aeval (Q : MvPolynomial (Fin 3) K) :
    graphPointPolynomial Q = MvPolynomial.aeval (graphCoordinate (K := K)) Q := by
  let f := ((chartSplit (K := K)).toAlgHom.comp toChart).comp (rename pointIndex)
  have eq : f = MvPolynomial.aeval graphCoordinate := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [f, AlgHom.comp_apply, rename_X, aeval_X]
    fin_cases i
    · change chartSplit (toChart (MvPolynomial.X (0 : Fin 5) : Ring5 K)) = graphCoordinate 0
      simp [toChart, graphCoordinate, chartSplit_root]
    · change chartSplit (toChart (MvPolynomial.X (1 : Fin 5) : Ring5 K)) = graphCoordinate 1
      have a : chartSplit (MvPolynomial.X (1 : Fin 5) : Ring5 K) = _ :=
        chartSplit_matrix (0 : Fin 4)
      have b : chartSplit (MvPolynomial.X (3 : Fin 5) : Ring5 K) = _ :=
        chartSplit_matrix (2 : Fin 4)
      simp [toChart, graphCoordinate, chartSplit_root, a, b, add_comm]
    · change chartSplit (toChart (MvPolynomial.X (2 : Fin 5) : Ring5 K)) = graphCoordinate 2
      have a : chartSplit (MvPolynomial.X (2 : Fin 5) : Ring5 K) = _ :=
        chartSplit_matrix (1 : Fin 4)
      have b : chartSplit (MvPolynomial.X (4 : Fin 5) : Ring5 K) = _ :=
        chartSplit_matrix (3 : Fin 4)
      simp [toChart, graphCoordinate, chartSplit_root, a, b, add_comm]
  exact DFunLike.congr_fun eq Q

theorem graphCoordinate_degree (i : Fin 3) : (graphCoordinate (K := K) i).natDegree = 1 := by
  fin_cases i
  · exact Polynomial.natDegree_X
  · exact Polynomial.natDegree_linear (MvPolynomial.X_ne_zero _)
  · exact Polynomial.natDegree_linear (MvPolynomial.X_ne_zero _)

private theorem graphCoordinate_ne (i : Fin 3) : graphCoordinate (K := K) i ≠ 0 := by
  intro zero
  have degree := graphCoordinate_degree (K := K) i
  simp [zero] at degree

/-- The two surviving slope exponents of an original point monomial. -/
def slopeExponent (m : Fin 3 →₀ ℕ) : Chart →₀ ℕ :=
  Finsupp.single (chartEntry 2) (m 1) + Finsupp.single (chartEntry 3) (m 2)

private theorem slope_ne : chartEntry 2 ≠ chartEntry 3 :=
  chartEntry.injective.ne (by decide)

private theorem fullDegree (m : Fin 3 →₀ ℕ) : m.degree = m 0 + m 1 + m 2 := by
  change (m.sum fun _ a => a) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]

theorem slopeExponent_inj_at_degree {m n : Fin 3 →₀ ℕ}
    (sameDegree : m.degree = n.degree) (sameSlope : slopeExponent m = slopeExponent n) :
    m = n := by
  classical
  have a := congrArg (fun x : Chart →₀ ℕ => x (chartEntry 2)) sameSlope
  have b := congrArg (fun x : Chart →₀ ℕ => x (chartEntry 3)) sameSlope
  have ea : m 1 = n 1 := by
    simpa [slopeExponent, Finsupp.add_apply, Ne.symm slope_ne] using a
  have eb : m 2 = n 2 := by
    simpa [slopeExponent, Finsupp.add_apply, slope_ne] using b
  rw [fullDegree, fullDegree] at sameDegree
  ext i
  fin_cases i
  · change m 0 = n 0
    omega
  · exact ea
  · exact eb

private theorem graph_monomial (m : Fin 3 →₀ ℕ) (c : K) :
    graphPointPolynomial (monomial m c) =
      Polynomial.C (MvPolynomial.C c) * (graphCoordinate 0 ^ (m 0) *
        graphCoordinate 1 ^ (m 1) * graphCoordinate 2 ^ (m 2)) := by
  rw [graphPointPolynomial_eq_aeval, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three]
  rfl

private theorem graph_monomial_degree (m : Fin 3 →₀ ℕ) {c : K} (cn : c ≠ 0) :
    (graphPointPolynomial (monomial m c)).natDegree = m.degree := by
  have c_nonzero : (MvPolynomial.C c : ChartCoeffs K) ≠ 0 := by simpa using cn
  rw [graph_monomial, Polynomial.natDegree_C_mul c_nonzero,
    Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero _ (graphCoordinate_ne 0))
      (pow_ne_zero _ (graphCoordinate_ne 1))) (pow_ne_zero _ (graphCoordinate_ne 2)),
    Polynomial.natDegree_mul (pow_ne_zero _ (graphCoordinate_ne 0)) (pow_ne_zero _ (graphCoordinate_ne 1)),
    Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_pow]
  simp [graphCoordinate_degree, fullDegree]

private theorem graph_monomial_top (m : Fin 3 →₀ ℕ) {c : K} (cn : c ≠ 0) :
    (graphPointPolynomial (monomial m c)).coeff m.degree = monomial (slopeExponent m) c := by
  rw [← graph_monomial_degree m cn, Polynomial.coeff_natDegree, graph_monomial]
  simp only [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_C]
  have one : (graphCoordinate (K := K) 1).leadingCoeff = MvPolynomial.X (chartEntry 2) :=
    Polynomial.leadingCoeff_linear (MvPolynomial.X_ne_zero _)
  have two : (graphCoordinate (K := K) 2).leadingCoeff = MvPolynomial.X (chartEntry 3) :=
    Polynomial.leadingCoeff_linear (MvPolynomial.X_ne_zero _)
  have zer : (graphCoordinate (K := K) 0).leadingCoeff = 1 := Polynomial.leadingCoeff_X
  rw [one, two, zer, one_pow, one_mul, slopeExponent, monomial_add_single,
    ← zero_add (Finsupp.single (chartEntry 2) (m 1)), monomial_add_single, ← MvPolynomial.C_apply,
    mul_assoc]

/-- The support argument prevents cancellation in the highest t coefficient. -/
theorem graphPointPolynomial_natDegree (Q : MvPolynomial (Fin 3) K) (nonzero : Q ≠ 0) :
    (graphPointPolynomial Q).natDegree = Q.totalDegree := by
  classical
  let f := ((chartSplit (K := K)).toAlgHom.comp toChart).comp (rename pointIndex)
  have expansion : graphPointPolynomial Q =
      ∑ m ∈ Q.support, graphPointPolynomial (monomial m (Q.coeff m)) := by
    change f Q = _
    conv_lhs => rw [Q.as_sum, map_sum]
    rfl
  have degreeBound (m) (hm : m ∈ Q.support) : m.degree ≤ Q.totalDegree := le_totalDegree hm
  apply le_antisymm
  · rw [expansion]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun m hm => by
      rw [graph_monomial_degree m (mem_support_iff.mp hm)]
      exact degreeBound m hm)
  · apply Polynomial.le_natDegree_of_ne_zero
    obtain ⟨m, mIn, mTop⟩ := Q.support.exists_mem_eq_sup (support_nonempty.mpr nonzero)
      (fun m => m.sum fun _ a => a)
    have mDegree : m.degree = Q.totalDegree := mTop.symm
    have isolates : ((graphPointPolynomial Q).coeff Q.totalDegree).coeff (slopeExponent m) = Q.coeff m := by
      rw [expansion, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum, Finset.sum_eq_single m]
      · rw [← mDegree, graph_monomial_top m (mem_support_iff.mp mIn), coeff_monomial, ite_eq_left rfl]
      · intro n nIn n_ne
        by_cases equal : n.degree = Q.totalDegree
        · rw [← equal, graph_monomial_top n (mem_support_iff.mp nIn), coeff_monomial,
            ite_eq_right (fun slopes => n_ne (slopeExponent_inj_at_degree (equal.trans mDegree.symm) slopes))]
        · have less : n.degree < Q.totalDegree := lt_of_le_of_ne (degreeBound n nIn) equal
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show
            (graphPointPolynomial (monomial n (Q.coeff n))).natDegree < Q.totalDegree by
              rwa [graph_monomial_degree n (mem_support_iff.mp nIn)])]
          rfl
      · exact fun bad => (bad mIn).elim
    intro vanished
    rw [vanished, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at isolates
    exact (mem_support_iff.mp mIn) isolates.symm

end

end KiwiLean.R402.FixedRootGraphDegree
