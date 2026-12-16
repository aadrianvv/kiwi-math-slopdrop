module

public import KiwiLean.R402.ChartKernelSquareZero
public import KiwiLean.R402.ApolarDoubleCutKernel

/-!
# A codimension-four dip gives a nonzero square-zero family

Pass from the first-half Hilbert dip to the literal apolar quotient.
Every pair of graph annihilators gives a nonzero double-cut functional, and
the actual complementary trace pairing turns it into a common-kernel vector.
Polynomial selection on the graph chart makes these vectors an actual family;
transverse pairs force the entire span to have zero product with itself.

The smaller-socle monotonicity hypothesis is kept explicit, as in the
minimal-counterexample argument. Nothing here uses the later mixed-jet bounds.
-/

@[expose] public section

namespace KiwiLean.R402.ApolarChartFamily

open Module MvPolynomial
open R401.ApolarTrace R401.ApolarAlgebra R401.InverseSystemQuotient R401.GenericRankOpen
open ApolarPolar HyperplaneSequence MinimalDip ApolarDoubleCutKernel
open SquareZeroSpan PolynomialOpenSpan GrassmannianSquareZero ChartKernelSquareZero

noncomputable section

abbrev Vars := Fin 2 ⊕ Fin 2

variable (K : Type*) [Field K]

/-- Regard four scalar coordinates as the coefficients of an actual
homogeneous degree-one polynomial operator. -/
def coordinateLinear : Coordinates K →ₗ[K] H Vars K 1 :=
  (Pi.basisFun K Vars).constr K (fun j => ⟨X j, isHomogeneous_X K j⟩)

theorem coordinateLinear_surjective : Function.Surjective (coordinateLinear K) := by
  classical
  let U := H Vars K 1
  let g := U.subtype.comp (coordinateLinear K)
  have covers : U ≤ LinearMap.range g := by
    change homogeneousSubmodule Vars K 1 ≤ _
    rw [homogeneousSubmodule_one_eq_span_X]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨Pi.basisFun K Vars j,?_⟩
    simp only [g,LinearMap.comp_apply,coordinateLinear,Basis.constr_basis,Submodule.subtype_apply]
  intro p
  obtain ⟨v,eq⟩ := covers p.property
  exact ⟨v,Subtype.ext eq⟩

variable {K} {d : ℕ}

/-- Coordinate linear forms, now viewed in the literal apolar quotient. -/
def chartForms (top : H Vars K d →ₗ[K] K) : Coordinates K →ₗ[K] AlgebraOf top :=
  ((quotientMap top).toLinearMap.domRestrict (H Vars K 1)).comp (coordinateLinear K)

theorem chartForms_range (top : H Vars K d →ₗ[K] K) :
    LinearMap.range (chartForms top) = grade top 1 := by
  rw [chartForms,LinearMap.range_comp,LinearMap.range_eq_top.mpr (coordinateLinear_surjective K),
    Submodule.map_top]
  exact LinearMap.range_domRestrict _ _

/-- Each of the two annihilators of the graph is a genuine linear cut. -/
def chartCutForm (x : Chart → K) (j : Fin 2) : H Vars K 1 :=
  coordinateLinear K (annihilatorForm x j)

variable {ι : Type*} [Fintype ι]

/-- Section 1 of R402: a first-half dip, together with smaller-socle
monotonicity if needed, produces a nonzero degree-(i-1) span E with E²=0.
The witness is a polynomial family on the principal open of the two-plane
graph chart, and each value is killed by both corresponding graph forms. -/
theorem dip_gives_chart_squareZero_family [Infinite K] {i : ℕ}
    (hi : 0 < i) (half : 2 * i ≤ d)
    (top : H Vars K d →ₗ[K] K) (topNonzero : top≠0)
    (dip : finrank K (quotientPiece (apolarIdeal top) i) <
      finrank K (quotientPiece (apolarIdeal top) (i-1)))
    (smaller_socle : 2 * i < d → ∀ L : H Vars K 1,
      finrank K (quotientPiece (apolarIdeal (polarTop top L)) (i-1)) ≤
      finrank K (quotientPiece (apolarIdeal (polarTop top L)) i))
    (e : Basis ι K (AlgebraOf top)) :
    ∃ (q : MvPolynomial Chart K) (P : ι → MvPolynomial Chart K), q≠0 ∧
      (∀ x : Chart → K, MvPolynomial.eval x q ≠ 0 →
        evaluatedVector e P x ≠ 0 ∧ evaluatedVector e P x ∈ grade top (i-1) ∧
          ∀ j, chartForms top (annihilatorForm x j) ∈
            linearKillers (gradedSource top topNonzero) (evaluatedVector e P x)) ∧
      let E := Submodule.span K ((evaluatedVector e P) '' {x | MvPolynomial.eval x q ≠ 0})
      E ≠ ⊥ ∧ E ≤ grade top (i-1) ∧ E * E = ⊥ := by
  classical
  let S := gradedSource top topNonzero
  let s := i-1
  let _ : Module.Finite K (AlgebraOf top) := algebra_finite top
  let f := Module.finBasis K (S.piece s)
  have below : s + s < d := by dsimp [s]; omega
  have nontrivialFiber (x : Chart → K) (_ : MvPolynomial.eval x (1 : MvPolynomial Chart K) ≠ 0) :
      ∃ u : S.piece s, u≠0 ∧
        ∀ j, u.val * chartForms top (annihilatorForm x j) = 0 := by
    let L := chartCutForm x 0
    let M := chartCutForm x 1
    have cutNonzero := second_cut_of_first_half_dip hi half top L M dip
      (fun smaller => smaller_socle smaller L)
    have degreeEq : d-s=d-i+1 := by dsimp [s]; omega
    rw [← degreeEq] at cutNonzero
    obtain ⟨u,uNonzero,left,right⟩ := exists_nonzero_common_kernel top topNonzero
      (s:=s) (by dsimp [s]; omega) L M cutNonzero
    refine ⟨u,uNonzero,?_⟩
    intro j
    fin_cases j
    · exact left
    · exact right
  obtain ⟨q,P,qNe,selected,squareZero⟩ := exists_squareZero_chart_family S below
    (chartForms top) (chartForms_range top) e f 1 one_ne_zero nontrivialFiber
  refine ⟨q,P,qNe,(fun x hx => (selected x hx).2),?_,?_,squareZero⟩
  · intro spanZero
    have somePoint : ∃ x : Chart → K, MvPolynomial.eval x q ≠ 0 := by
      by_contra! vanish
      exact qNe (zero_of_all_evaluations q vanish)
    obtain ⟨x,hx⟩ := somePoint
    have mem : evaluatedVector e P x ∈
        Submodule.span K ((evaluatedVector e P) '' {x | MvPolynomial.eval x q ≠ 0}) :=
      Submodule.subset_span ⟨x,hx,rfl⟩
    rw [spanZero,Submodule.mem_bot] at mem
    exact (selected x hx).2.1 mem
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (selected x hx).2.2.1

end

end KiwiLean.R402.ApolarChartFamily
