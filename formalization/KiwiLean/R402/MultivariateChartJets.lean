module

public import KiwiLean.R402.ChartJetFiltration

@[expose] public section

/-!
# Directional and multivariate homogeneous jets agree

The coefficient of t^n on every line through the base is exactly
evaluation of the homogeneous degree-n component after translating
the chart. This upgrades the genuine directional jet space to actual
polynomials in the four matrix entries, where the determinant of
partial derivatives can be applied without an extra realization premise.
-/

namespace KiwiLean.R402.MultivariateChartJets

open scoped BigOperators
open Module MvPolynomial
open R401.GenericRankOpen
open R402.GrassmannianSquareZero R402.TransverseSubstitution R402.TransverseCoefficients R402.ChartJetFiltration

noncomputable section

variable {K : Type*} [Field K]

def translateChart (base : Chart → K) : MvPolynomial Chart K →ₐ[K] MvPolynomial Chart K :=
  MvPolynomial.aeval (fun i => C (base i) + X i)

private def scaleDirection (A : Chart → K) : MvPolynomial Chart K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (A i))

private theorem line_is_scale_after_translate (base A : Chart → K) (p : MvPolynomial Chart K) :
    linePolynomial base A p = scaleDirection A (translateChart base p) := by
  have eq : linePolynomial base A = (scaleDirection A).comp (translateChart base) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [linePolynomial,MvPolynomial.aeval_X,AlgHom.comp_apply,translateChart,
      map_add,scaleDirection,MvPolynomial.aeval_C,Polynomial.algebraMap_apply,Algebra.algebraMap_self,RingHom.id_apply,mul_comm]
  exact DFunLike.congr_fun eq p

private theorem scale_homogeneous (A : Chart → K) {p : MvPolynomial Chart K} {n : ℕ}
    (homogeneous : p.IsHomogeneous n) :
    scaleDirection A p = Polynomial.X^n * Polynomial.C (MvPolynomial.eval A p) := by
  rw [scaleDirection,aeval_scale_homogeneous homogeneous]
  have constants := MvPolynomial.comp_aeval_apply A (Algebra.ofId K (Polynomial K)) p
  exact congrArg (fun x => Polynomial.X^n * x) constants.symm

private theorem scale_coeff (A : Chart → K) {p : MvPolynomial Chart K} {r : ℕ}
    (h : p.IsHomogeneous r) (n : ℕ) :
    (scaleDirection A p).coeff n = if n=r then MvPolynomial.eval A p else 0 := by
  rw [scale_homogeneous A h,mul_comm,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial]
  simp only [eq_comm]

/-- Algebraic identity between the n-th directional derivative coefficient
and evaluation of the actual multivariate homogeneous numerator. -/
theorem direction_coeff_eq_eval_part (base A : Chart → K) (p : MvPolynomial Chart K) (n : ℕ) :
    (linePolynomial base A p).coeff n =
      MvPolynomial.eval A (homogeneousComponent n (translateChart base p)) := by
  rw [line_is_scale_after_translate]
  let q := translateChart base p
  let m := max q.totalDegree n + 1
  have total : (∑ r ∈ Finset.range m, homogeneousComponent r q) = q := by
    calc
      _ = ∑ r ∈ Finset.range (q.totalDegree+1), homogeneousComponent r q := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by dsimp [m]; omega))
        intro r _ unseen
        exact homogeneousComponent_eq_zero r q (by
          have high : q.totalDegree+1 ≤ r := by simpa only [Finset.mem_range,not_lt] using unseen
          omega)
      _ = q := sum_homogeneousComponent _
  change (scaleDirection A q).coeff n = MvPolynomial.eval A (homogeneousComponent n q)
  conv_lhs => rw [← total]
  rw [map_sum,Polynomial.finsetSum_coeff]
  simp_rw [scale_coeff A (homogeneousComponent_isHomogeneous _ _) n]
  rw [Finset.sum_eq_single n]
  · simp
  · intro r _ ne
    rw [ite_eq_right (Ne.symm ne)]
  · intro unseen
    exact (unseen (Finset.mem_range.mpr (by dsimp [m]; omega))).elim

variable {V : Type*} [AddCommGroup V] [Module K V]

def polynomialJet (T : V →ₗ[K] MvPolynomial Chart K) (base : Chart → K) (n : ℕ) :
    V →ₗ[K] MvPolynomial Chart K :=
  (homogeneousComponent n).comp ((translateChart base).toLinearMap.comp T)

theorem eval_polynomialJet (T : V →ₗ[K] MvPolynomial Chart K) (base A : Chart → K) (n : ℕ) (v : V) :
    MvPolynomial.eval A (polynomialJet T base n v) = jetCoefficient T base n v A :=
  (direction_coeff_eq_eval_part base A (T v) n).symm

def polynomialJetSpace (T : V →ₗ[K] MvPolynomial Chart K) (base : Chart → K) (n : ℕ) :
    Submodule K (MvPolynomial Chart K) :=
  (lowerTests T base n).map (polynomialJet T base n)

def chartEvaluation : MvPolynomial Chart K →ₗ[K] ((Chart → K) → K) :=
  LinearMap.pi (fun x => (MvPolynomial.aeval x).toLinearMap)

theorem chartEvaluation_injective [Infinite K] : Function.Injective (chartEvaluation (K:=K)) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro p zero
  apply (Submodule.mem_bot K).mpr
  apply zero_of_all_evaluations p
  intro x
  exact congrFun (LinearMap.mem_ker.mp zero) x

theorem polynomialJet_dimension [Infinite K] (T : V →ₗ[K] MvPolynomial Chart K) (base : Chart → K)
    (n : ℕ) : finrank K (polynomialJetSpace T base n) = finrank K (jetSpace T base n) := by
  let S := polynomialJetSpace T base n
  let E := (chartEvaluation (K:=K)).domRestrict S
  have range : E.range = jetSpace T base n := by
    rw [LinearMap.range_domRestrict]
    change ((lowerTests T base n).map (polynomialJet T base n)).map chartEvaluation =
      (lowerTests T base n).map (jetCoefficient T base n)
    rw [← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro v
    funext A
    exact eval_polynomialJet T base A n v
  have injective : Function.Injective E :=
    fun u v same => Subtype.ext (chartEvaluation_injective same)
  rw [← range,LinearMap.finrank_range_of_inj injective]

end

end KiwiLean.R402.MultivariateChartJets
