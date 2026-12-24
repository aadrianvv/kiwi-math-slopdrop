module

public import KiwiLean.R402.ChartJetFiltration
public import KiwiLean.R402.SquareZeroHilbertBudget

@[expose] public section

/-!
# The true directional jet budget is the span dimension

An ambient polynomial trace is zero precisely when the corresponding
degree test pairs to zero with every selected vector on the chart
open. Polynomial continuation makes this equivalent to the perfect
trace on their entire span. Thus the polynomial trace has rank exactly
dim E, and the actual directional jet layers fit inside that rank.
-/

namespace KiwiLean.R402.AmbientJetRankBudget

open scoped BigOperators
open Module MvPolynomial
open R401.ApolarTrace R401.ApolarAlgebra R401.PencilCost
open R402.ApolarChartFamily R402.GrassmannianSquareZero R402.PolynomialOpenSpan
open R402.GraphBinaryRestriction R402.SquareZeroHilbertBudget R402.ChartJetFiltration

noncomputable section

variable {K : Type*} [Field K] {d : ℕ} {ι : Type*} [Fintype ι]

/-- The actual span over all points of the principal open. -/
def chartSpan (top : H Vars K d →ₗ[K] K) (e : Basis ι K (AlgebraOf top))
    (P : ι → MvPolynomial Chart K) (q : MvPolynomial Chart K) : Submodule K (AlgebraOf top) :=
  Submodule.span K ((evaluatedVector e P) '' {x | MvPolynomial.eval x q ≠ 0})

theorem ambient_trace_kernel [Infinite K] (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    (q : MvPolynomial Chart K) (qNe : q ≠ 0) :
    (ambientTracePolynomial top s e P).ker = (pairedRepresentative top (chartSpan top e P q) s).ker := by
  let E := chartSpan top e P q
  ext f
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  change ambientTracePolynomial top s e P f = 0 ↔ pairedRepresentative top E s f = 0
  constructor
  · intro zero
    let test := (trace top).comp (LinearMap.mulLeft K (quotientMap top f))
    have all : E ≤ test.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,_hx,rfl⟩
      apply LinearMap.mem_ker.mpr
      have atPoint := eval_ambientTracePolynomial top s e P x f
      rw [zero,map_zero] at atPoint
      change trace top (quotientMap top f * evaluatedVector e P x) = 0
      simpa only [ambientInverseForm,LinearMap.domRestrict_apply,LinearMap.comp_apply,
        LinearMap.mulLeft_apply,AlgHom.toLinearMap_apply,mul_comm] using atPoint.symm
    apply LinearMap.ext
    intro u
    exact LinearMap.mem_ker.mp (all u.property)
  · intro vanished
    apply zero_of_vanish_on_principal_open _ q qNe
    intro x opened
    rw [eval_ambientTracePolynomial]
    let u : E := ⟨evaluatedVector e P x,Submodule.subset_span ⟨x,opened,rfl⟩⟩
    have atPoint := DFunLike.congr_fun vanished u
    change trace top (quotientMap top f * evaluatedVector e P x) = 0 at atPoint
    simpa only [ambientInverseForm,LinearMap.domRestrict_apply,LinearMap.comp_apply,
      LinearMap.mulLeft_apply,AlgHom.toLinearMap_apply,mul_comm] using atPoint

/-- The rank identification in the paragraph preceding (4). -/
theorem ambient_trace_range_finrank [Infinite K] (top : H Vars K d →ₗ[K] K) {s : ℕ}
    (inside : s≤d) (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    (q : MvPolynomial Chart K) (qNe : q ≠ 0) (inGrade : chartSpan top e P q ≤ grade top s) :
    finrank K (ambientTracePolynomial top s e P).range = finrank K (chartSpan top e P q) := by
  let _ : FiniteDimensional K (AlgebraOf top) := algebra_finite top
  have leftDim := (ambientTracePolynomial top s e P).quotKerEquivRange.finrank_eq
  rw [ambient_trace_kernel top s e P q qNe] at leftDim
  have rightDim := ((pairedRepresentative top (chartSpan top e P q) s).quotKerEquivOfSurjective
    (pairedRepresentative_surjective top _ inside inGrade)).finrank_eq
  rw [Subspace.dual_finrank_eq] at rightDim
  exact leftDim.symm.trans rightDim

theorem jet_sum_le_span_rank [Infinite K] (top : H Vars K d →ₗ[K] K) {s : ℕ}
    (inside : s≤d) (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    (q : MvPolynomial Chart K) (qNe : q ≠ 0) (inGrade : chartSpan top e P q ≤ grade top s)
    (A₀ : Chart → K) (N : ℕ) :
    (∑ n ∈ Finset.range N, finrank K (jetSpace (ambientTracePolynomial top s e P) A₀ n)) ≤
      finrank K (chartSpan top e P q) := by
  let _ : FiniteDimensional K (H Vars K (d-s)) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg Vars K (d-s))
  rw [← ambient_trace_range_finrank top inside e P q qNe inGrade]
  exact bound_jet_sum _ _ N

end

end KiwiLean.R402.AmbientJetRankBudget
