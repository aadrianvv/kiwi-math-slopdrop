module

public import KiwiLean.R402.FixedEquationSpecialization
public import KiwiLean.R402.PolynomialOpenSpan

@[expose] public section

/-!
# R402 §5: the fixed equation belongs to the actual annihilator J

In the Artinian apolar algebra, an ambient form kills a selected
complementary vector exactly when its genuine binary graph restriction
annihilates the binary inverse form. This is the perfect socle pairing
on the actual complementary grades. Pointwise vanishing on a smaller
principal open gives an identity of the coordinate polynomials, so the
fixed equation kills the original span, not just a newly chosen one.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedEquationAnnihilator

open MvPolynomial Module Finset
open R401.ApolarTrace R401.ApolarAlgebra
open GraphBinaryRestriction ApolarChartFamily GrassmannianSquareZero PolynomialOpenSpan ApolarDoubleCutKernel
open SquareZeroHilbertBudget FixedEquationSpecialization FixedProjectiveEquation
open FixedSurfaceLineTrace GenericChartRoot GenericPoweredFactors DominantRootDifferential
open scoped BigOperators Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- The actual binary product trace is the ambient socle product,
using the checked factorization through the graph restriction. -/
theorem graph_product_trace {d s b : ℕ} (top : H Vars K d →ₗ[K] K)
    (x : Chart → K) (u : AlgebraOf top)
    (kills : ∀ j, u * chartForms top (annihilatorForm x j) = 0)
    (within : b ≤ d - s) (F : H Vars K b) (Q : H Vars K (d - s - b)) :
    extendTop (binaryInverseForm top s u) (restrictToGraph x F.val * restrictToGraph x Q.val) =
      trace top (quotientMap top F.val * u * quotientMap top Q.val) := by
  let product : H Vars K (d - s) :=
    ⟨F.val * Q.val, by
      have grade := (show F.val.IsHomogeneous b from F.property).mul Q.property
      rwa [Nat.add_sub_of_le within] at grade⟩
  have evaluated : (restrictDegree x (d - s) product).val =
      restrictToGraph x F.val * restrictToGraph x Q.val := by
    change restrictToGraph x (F.val * Q.val) = _
    exact map_mul (restrictToGraph x) _ _
  rw [← evaluated, extendTop_at_top]
  change ((binaryInverseForm top s u).comp (restrictDegree x (d - s))) product = _
  rw [← inverse_form_factors top x u kills]
  change trace top (u * quotientMap top (F.val * Q.val)) = _
  rw [map_mul (quotientMap top)]
  congr 1
  ac_rfl

/-- A real selected vector is annihilated exactly when the rank-b chart
restriction belongs to its real binary apolar ideal. -/
theorem graph_apolar_iff_kills {d s b : ℕ} (top : H Vars K d →ₗ[K] K)
    (x : Chart → K) (u : grade top s) (within : b ≤ d - s)
    (cuts : ∀ j, u.val * chartForms top (annihilatorForm x j) = 0) (F : H Vars K b) :
    (restrictDegree x b F).val ∈ apolarIdeal (binaryInverseForm top s u.val) ↔
      quotientMap top F.val * u.val = 0 := by
  constructor
  · intro binary
    apply pairing_perfect top (b + s) (grade_mul top b s
      (Submodule.mul_mem_mul ⟨F.val, F.property, rfl⟩ u.property)) (Submodule.zero_mem _)
    rw [map_zero]
    ext z
    change trace top (quotientMap top F.val * u.val * z.val) = 0
    have adjust : d - (b + s) = d - s - b := by omega
    have z_grade : z.val ∈ grade top (d - s - b) := adjust ▸ z.property
    let z' : grade top (d - s - b) := ⟨z.val, z_grade⟩
    obtain ⟨Q, same⟩ := gradeOfRepresentative_surjective top (d - s - b) z'
    have rep : quotientMap top Q.val = z.val := congrArg Subtype.val same
    rw [← rep, ← graph_product_trace top x u.val cuts within F Q]
    exact (apolar_mem_iff_complement (binaryInverseForm top s u.val)
      (restrictDegree x b F).property).mp binary (restrictDegree x (d - s - b) Q)
  · intro killed
    apply (apolar_mem_iff_complement (binaryInverseForm top s u.val)
      (restrictDegree x b F).property).mpr
    intro Q
    have back : restrictToGraph x (includeDegree (d - s - b) Q).val = Q.val :=
      DFunLike.congr_fun (restrict_include_eq_id x) Q.val
    change extendTop (binaryInverseForm top s u.val) (restrictToGraph x F.val * Q.val) = 0
    rw [← back, graph_product_trace top x u.val cuts within, killed, zero_mul, map_zero]

section OriginalFamily

variable {ι : Type*} [Fintype ι]

/-- A linear function of the selected polynomial numerators vanishes
everywhere if it vanishes on one nonempty principal open. -/
theorem linear_vanish_of_open [Infinite K] {d : ℕ} (top : H Vars K d →ₗ[K] K)
    (e : Basis ι K (AlgebraOf top)) (family : ι → MvPolynomial Chart K)
    (f : AlgebraOf top →ₗ[K] AlgebraOf top)
    (opened : MvPolynomial Chart K) (opened_ne : opened ≠ 0)
    (vanishes : ∀ x : Chart → K, MvPolynomial.eval x opened ≠ 0 → f (evaluatedVector e family x) = 0) :
    ∀ x : Chart → K, f (evaluatedVector e family x) = 0 := by
  let component (i : ι) : MvPolynomial Chart K :=
    ∑ j, MvPolynomial.C (e.repr (f (e j)) i) * family j
  have computed (i : ι) (x : Chart → K) :
      MvPolynomial.eval x (component i) = e.repr (f (evaluatedVector e family x)) i := by
    classical
    simp only [component, evaluatedVector, map_sum, map_mul, eval_C, map_smul,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have zero (i : ι) : component i = 0 := by
    apply zero_of_vanish_on_principal_open _ opened opened_ne
    intro x hx
    rw [computed, vanishes x hx, map_zero, Finsupp.zero_apply]
  intro x
  apply e.repr.injective
  ext i
  rw [← computed, zero, map_zero, map_zero, Finsupp.zero_apply]

/-- The actual span defining J, using the original chosen chart open. -/
def selectedSpan {d : ℕ} (top : H Vars K d →ₗ[K] K)
    (e : Basis ι K (AlgebraOf top)) (family : ι → MvPolynomial Chart K)
    (prior : MvPolynomial Chart K) : Submodule K (AlgebraOf top) :=
  Submodule.span K ((evaluatedVector e family) '' {x | MvPolynomial.eval x prior ≠ 0})

/-- Membership in the original ambient J gives the needed binary
apolar restriction at every valid selected chart point. -/
theorem restriction_mem_apolar_of_spanAnnihilator {d s b : ℕ} (top : H Vars K d →ₗ[K] K)
    (e : Basis ι K (AlgebraOf top)) (family : ι → MvPolynomial Chart K)
    (prior : MvPolynomial Chart K) (x : Chart → K) (hx : MvPolynomial.eval x prior ≠ 0)
    (within : b ≤ d - s)
    (uGrade : evaluatedVector e family x ∈ grade top s)
    (cuts : ∀ j, evaluatedVector e family x * chartForms top (annihilatorForm x j) = 0)
    (F : H Vars K b) (inJ : F.val ∈ spanAnnihilator top (selectedSpan top e family prior)) :
    (restrictDegree x b F).val ∈ apolarIdeal (binaryInverseForm top s (evaluatedVector e family x)) := by
  exact (graph_apolar_iff_kills top x ⟨evaluatedVector e family x, uGrade⟩ within cuts F).mpr
    ((mem_spanAnnihilator top _ _).mp inJ _ (Submodule.subset_span ⟨x, hx, rfl⟩))

/-- Pointwise binary apolarity on a nonempty smaller chart yields actual
membership in the annihilator of the original selected span. -/
theorem spanAnnihilator_of_open_restrictions [Infinite K] {d s b : ℕ}
    (top : H Vars K d →ₗ[K] K) (e : Basis ι K (AlgebraOf top))
    (family : ι → MvPolynomial Chart K) (prior opened : MvPolynomial Chart K) (opened_ne : opened ≠ 0)
    (within : b ≤ d - s) (F : H Vars K b)
    (uGrade : ∀ x : Chart → K, MvPolynomial.eval x opened ≠ 0 → evaluatedVector e family x ∈ grade top s)
    (cuts : ∀ x : Chart → K, MvPolynomial.eval x opened ≠ 0 →
      ∀ j, evaluatedVector e family x * chartForms top (annihilatorForm x j) = 0)
    (binary : ∀ x : Chart → K, MvPolynomial.eval x opened ≠ 0 →
      (restrictDegree x b F).val ∈ apolarIdeal (binaryInverseForm top s (evaluatedVector e family x))) :
    F.val ∈ spanAnnihilator top (selectedSpan top e family prior) := by
  let f := LinearMap.mulLeft K (quotientMap top F.val)
  have everywhere := linear_vanish_of_open top e family f opened opened_ne (fun x hx =>
    (graph_apolar_iff_kills top x ⟨evaluatedVector e family x, uGrade x hx⟩
      within (cuts x hx) F).mp (binary x hx))
  apply (mem_spanAnnihilator top _ _).mpr
  have all : selectedSpan top e family prior ≤ f.ker :=
    Submodule.span_le.mpr (by rintro _ ⟨x, _, rfl⟩; exact LinearMap.mem_ker.mpr (everywhere x))
  exact fun v hv => LinearMap.mem_ker.mp (all hv)

set_option maxHeartbeats 500000 in
/-- The exact generic non-dominance hypothesis gives an actual nonzero
degree-b form in J; the chart binary equations remain the supplied
original family, not a new independent line trace. -/
theorem fixed_projective_mem_spanAnnihilator [Infinite K] {d s : ℕ}
    (top : H Vars K d →ₗ[K] K) (e : Basis ι K (AlgebraOf top))
    (family : ι → MvPolynomial Chart K) (prior : MvPolynomial Chart K) (prior_ne : prior ≠ 0)
    (p : (ChartCoeffs K)[X]) (p_ne : p ≠ 0) (positive : 0 < p.natDegree)
    (within : p.natDegree ≤ d - s)
    (nonDominant : ∀ i : ↥(factorSupport (monicFraction p)),
      ¬ Function.Injective (((value i.val).comp toChart).comp (rename pointIndex)))
    (uGrade : ∀ x : Chart → K, MvPolynomial.eval x prior ≠ 0 → evaluatedVector e family x ∈ grade top s)
    (cuts : ∀ x : Chart → K, MvPolynomial.eval x prior ≠ 0 →
      ∀ j, evaluatedVector e family x * chartForms top (annihilatorForm x j) = 0)
    (binary : ∀ x : Chart → K, MvPolynomial.eval x prior ≠ 0 →
      ∃ U : H (Fin 2) K p.natDegree, U.val ∈ apolarIdeal (binaryInverseForm top s (evaluatedVector e family x)) ∧
        dehom U.val = p.map (MvPolynomial.eval x)) :
    ∃ (P : H Vars K p.natDegree) (opened : MvPolynomial Chart K), P.val ≠ 0 ∧ opened ≠ 0 ∧
      P.val ∈ spanAnnihilator top (selectedSpan top e family prior) ∧
      ∀ x : Chart → K, MvPolynomial.eval x opened ≠ 0 →
        MvPolynomial.eval x prior ≠ 0 ∧ MvPolynomial.eval x p.leadingCoeff ≠ 0 ∧
        ∀ U : H (Fin 2) K p.natDegree, dehom U.val = p.map (MvPolynomial.eval x) →
          ∃ a : K, a ≠ 0 ∧ restrictDegree x p.natDegree P = a • U := by
  obtain ⟨P, opened, PN, ON, compare⟩ := exists_fixed_chart_open p_ne positive prior prior_ne nonDominant
  have apolar_on_open (x : Chart → K) (hx : MvPolynomial.eval x opened ≠ 0) :
      (restrictDegree x p.natDegree P).val ∈ apolarIdeal (binaryInverseForm top s (evaluatedVector e family x)) := by
    obtain ⟨U, Uin, exactU⟩ := binary x (compare x hx).1
    obtain ⟨a, _, heq⟩ := (compare x hx).2.2 U exactU
    rw [heq]
    change a • U.val ∈ apolarIdeal (binaryInverseForm top s (evaluatedVector e family x))
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact (apolarIdeal _).mul_mem_left _ Uin
  exact ⟨P, opened, PN, ON, spanAnnihilator_of_open_restrictions (s := s) top e family prior opened
    ON within P (fun x hx => uGrade x (compare x hx).1)
    (fun x hx => cuts x (compare x hx).1) apolar_on_open, compare⟩

end OriginalFamily

end

end KiwiLean.R402.FixedEquationAnnihilator
