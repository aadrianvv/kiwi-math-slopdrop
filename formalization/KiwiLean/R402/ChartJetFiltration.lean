module

public import KiwiLean.R402.TransverseCoefficients

@[expose] public section

/-!
# The actual directional coefficient filtration of the chart trace

Vanishing of the first n directional coefficients is a linear
condition. Its next coefficient image is a jet layer, and kernel
identification gives the exact adjacent rank-nullity identity. Every
layer count is charged only to the rank of the underlying polynomial
family map, not to the possibly larger polynomial input dimension.
-/

namespace KiwiLean.R402.ChartJetFiltration

open scoped BigOperators
open MvPolynomial Module
open R401.ApolarTrace R401.ApolarAlgebra
open R402.ApolarChartFamily R402.GrassmannianSquareZero R402.PolynomialOpenSpan
open R402.GraphBinaryRestriction R402.TransverseSubstitution R402.TransverseCoefficients

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Assign to each direction the coefficient of t^n along its line. -/
def jetCoefficient (T : V →ₗ[K] MvPolynomial Chart K) (base : Chart → K) (n : ℕ) :
    V →ₗ[K] ((Chart → K) → K) :=
  (LinearMap.pi (fun A => (Polynomial.lcoeff K n).comp (linePolynomial base A).toLinearMap)).comp T

def lowerTests (T : V →ₗ[K] MvPolynomial Chart K) (base : Chart → K) (n : ℕ) : Submodule K V :=
  ⨅ r : Fin n, (jetCoefficient T base r).ker

theorem mem_lowerTests (T : V →ₗ[K] MvPolynomial Chart K) (base : Chart → K) {n : ℕ} {v : V} :
    v ∈ lowerTests T base n ↔ ∀ r<n, ∀ A : Chart → K, (linePolynomial base A (T v)).coeff r = 0 := by
  rw [lowerTests,Submodule.mem_iInf]
  constructor
  · intro h r hr A
    exact congrFun (LinearMap.mem_ker.mp (h ⟨r,hr⟩)) A
  · intro h r
    apply LinearMap.mem_ker.mpr
    funext A
    exact h r r.isLt A

theorem lowerTests_antitone (T : V →ₗ[K] MvPolynomial Chart K) (base : Chart → K) :
    Antitone (lowerTests T base) := by
  intro n m order v hm
  rw [mem_lowerTests] at hm ⊢
  exact fun r hr => hm r (hr.trans_le order)

def jetSpace (T : V →ₗ[K] MvPolynomial Chart K) (base : Chart → K) (n : ℕ) :
    Submodule K ((Chart → K) → K) :=
  (lowerTests T base n).map (jetCoefficient T base n)

variable [FiniteDimensional K V]

theorem adjacent_jet_rank (T : V →ₗ[K] MvPolynomial Chart K) (base : Chart → K) (n : ℕ) :
    finrank K (jetSpace T base n) + finrank K (lowerTests T base (n+1)) =
      finrank K (lowerTests T base n) := by
  let L := lowerTests T base n
  let D := lowerTests T base (n+1)
  let F := (jetCoefficient T base n).domRestrict L
  have rangeEq : F.range = jetSpace T base n := LinearMap.range_domRestrict _ _
  have kerEq : F.ker = D.comap L.subtype := by
    ext v
    rw [LinearMap.mem_ker]
    change (jetCoefficient T base n) v.val = 0 ↔ v.val ∈ lowerTests T base (n+1)
    rw [mem_lowerTests]
    constructor
    · intro zero r hr A
      by_cases eq : r=n
      · subst r
        exact congrFun zero A
      · exact (mem_lowerTests T base).mp v.property r (by omega) A
    · intro tests
      funext A
      exact tests n (by omega) A
  have dimKer : finrank K F.ker = finrank K D := by
    rw [kerEq,← Submodule.finrank_map_subtype_eq L,Submodule.map_comap_subtype,
      inf_eq_right.mpr (lowerTests_antitone T base (by omega : n≤n+1))]
  have rank := LinearMap.finrank_range_add_finrank_ker F
  rwa [rangeEq,dimKer] at rank

theorem jet_rank_sum (T : V →ₗ[K] MvPolynomial Chart K) (base : Chart → K) (N : ℕ) :
    (∑ n ∈ Finset.range N, finrank K (jetSpace T base n)) + finrank K (lowerTests T base N) =
      finrank K V := by
  induction N with
  | zero =>
    have full : lowerTests T base 0 = ⊤ := by
      ext v
      simp [mem_lowerTests]
    rw [Finset.range_zero,Finset.sum_empty,zero_add,full,finrank_top]
  | succ N previous =>
    rw [Finset.sum_range_succ,add_assoc,adjacent_jet_rank T base N]
    exact previous

/-- This is the filtration inequality in R402 §2, protected against
counting any invisible directions in the original test space. -/
theorem bound_jet_sum (T : V →ₗ[K] MvPolynomial Chart K) (base : Chart → K) (N : ℕ) :
    (∑ n ∈ Finset.range N, finrank K (jetSpace T base n)) ≤ finrank K T.range := by
  have kernel_in_domain : T.ker ≤ lowerTests T base N := by
    intro v hv
    apply (mem_lowerTests T base).mpr
    intro r _ A
    rw [LinearMap.mem_ker.mp hv,map_zero,Polynomial.coeff_zero]
  have kernel_dim := Submodule.finrank_mono kernel_in_domain
  have full_dim := jet_rank_sum T base N
  have range_dim := LinearMap.finrank_range_add_finrank_ker T
  omega

section Ambient

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The entire actual ambient trace family as a polynomial-valued
linear map, before restriction to one parameter line. -/
def ambientTracePolynomial (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K) :
    H Vars K (d-s) →ₗ[K] MvPolynomial Chart K :=
  ∑ j, (ambientInverseForm top s (e j)).smulRight (P j)

theorem line_ambientTracePolynomial (top : H Vars K d →ₗ[K] K) (s : ℕ) (e : Basis ι K (AlgebraOf top))
    (P : ι → MvPolynomial Chart K) (A₀ A : Chart → K) (f : H Vars K (d-s)) :
    linePolynomial A₀ A (ambientTracePolynomial top s e P f) =
      ambientTraceLine top s e P A₀ A f := by
  simp only [ambientTracePolynomial,LinearMap.sum_apply,LinearMap.smulRight_apply,map_sum,
    Algebra.smul_def,map_mul,AlgHom.commutes,Polynomial.algebraMap_apply,ambientTraceLine,familyOnLine]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem eval_ambientTracePolynomial (top : H Vars K d →ₗ[K] K) (s : ℕ) (e : Basis ι K (AlgebraOf top))
    (P : ι → MvPolynomial Chart K) (x : Chart → K) (f : H Vars K (d-s)) :
    MvPolynomial.eval x (ambientTracePolynomial top s e P f) =
      ambientInverseForm top s (evaluatedVector e P x) f := by
  have atBase : lineChart x 0 (0 : K) = x := by funext a; simp [lineChart]
  have equality := eval_ambientTraceLine top s e P x 0 f 0
  rw [← line_ambientTracePolynomial,eval_linePolynomial,atBase] at equality
  exact equality

/-- The exact pure transverse functions of (4) lie in the actual
ambient n-th jet layer, with all lower coefficient conditions checked. -/
theorem transverseTest_mem_actual_jets [Infinite K] (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    (openPoly : MvPolynomial Chart K) (A₀ : Chart → K)
    (baseOnOpen : MvPolynomial.eval A₀ openPoly ≠ 0)
    (kills : ∀ x : Chart → K, MvPolynomial.eval x openPoly ≠ 0 →
      ∀ j, evaluatedVector e P x * chartForms top (annihilatorForm x j) = 0)
    {n : ℕ} (within : n ≤ d-s) (h : H (Fin 2) K (d-s-n)) (q : H (Fin 2) K n) :
    (fun A => binaryInverseForm top s (evaluatedVector e P A₀) (binaryTest within A h q)) ∈
      jetSpace (ambientTracePolynomial top s e P) A₀ n := by
  refine ⟨ambientTest within A₀ h q,?_ ,?_⟩
  · apply (mem_lowerTests _ _).mpr
    intro r hr A
    rw [line_ambientTracePolynomial]
    exact (transverse_initial_coefficient top s e P openPoly A₀ A baseOnOpen kills within h q).1 r hr
  · funext A
    change (linePolynomial A₀ A (ambientTracePolynomial top s e P (ambientTest within A₀ h q))).coeff n = _
    rw [line_ambientTracePolynomial]
    exact (transverse_initial_coefficient top s e P openPoly A₀ A baseOnOpen kills within h q).2

end Ambient

end

end KiwiLean.R402.ChartJetFiltration
