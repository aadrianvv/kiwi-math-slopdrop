import KiwiLean.R402.FixedSurfaceActualImageBound
import KiwiLean.R402.SelectedFixedOrDominant

/-!
# R402 §5: the actual fixed branch contradicts the minimal dip

Use the original selected square-zero span, not a supplied dimension
identity. Its part of the apolar grade is identified with its actual
degree quotient. The fixed equation kills that span, and its square
polar has smaller socle, so the exact original colon-kernel budget
applies. The previously derived Eq. (11) discharges both image bounds.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedSurfaceBranchClosed

open MvPolynomial Module
open R401.ApolarTrace R401.ApolarAlgebra R401.InverseSystemQuotient
open GraphBinaryRestriction GrassmannianSquareZero PolynomialOpenSpan
open SquareZeroHilbertBudget ApolarDoubleCutKernel ApolarChartFamily HyperplaneSequence
open FixedEquationAnnihilator FixedSurfaceActualImageBound FixedSurfacePolar
open FixedSurfaceRankBudget FixedSurfacePrincipalSequence FixedSurfaceContradiction

noncomputable section

variable {K : Type*} [Field K]

/-- The graded apolar presentation map is injective when no additional
ideal is imposed. -/
theorem gradeToOwnQuotient_injective {d : ℕ} (top : H Vars K d →ₗ[K] K) (s : ℕ) :
    Function.Injective (gradeToQuotient top (apolarIdeal top) le_rfl s) := by
  apply LinearMap.ker_eq_bot.mp
  ext u
  obtain ⟨F, rfl⟩ := gradeOfRepresentative_surjective top s u
  rw [LinearMap.mem_ker, gradeToQuotient_on_representative,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_bot]
  change F.val ∈ apolarIdeal top ↔ gradeOfRepresentative top s F = 0
  rw [Subtype.ext_iff]
  exact (quotientMap_zero_iff top F.val).symm

/-- The selected space in its exact polynomial presentation, degree s. -/
def presentedSpan {d : ℕ} (top : H Vars K d →ₗ[K] K)
    (E : Submodule K (AlgebraOf top)) (s : ℕ) : Submodule K (quotientPiece (apolarIdeal top) s) :=
  (E.comap (grade top s).subtype).map (gradeToQuotient top (apolarIdeal top) le_rfl s)

theorem presentedSpan_rank {d : ℕ} (top : H Vars K d →ₗ[K] K)
    (E : Submodule K (AlgebraOf top)) (s : ℕ) (graded : E ≤ grade top s) :
    finrank K (presentedSpan top E s) = finrank K E := by
  let Egrade := E.comap (grade top s).subtype
  let f : Egrade →ₗ[K] quotientPiece (apolarIdeal top) s :=
    (gradeToQuotient top (apolarIdeal top) le_rfl s).domRestrict Egrade
  have inj : Function.Injective f :=
    (gradeToOwnQuotient_injective top s).comp (Submodule.injective_subtype Egrade)
  rw [presentedSpan, ← LinearMap.range_domRestrict]
  change finrank K f.range = finrank K E
  rw [LinearMap.finrank_range_of_inj inj, ← Submodule.finrank_map_subtype_eq (grade top s)]
  change finrank K (Submodule.map (grade top s).subtype (E.comap (grade top s).subtype)) = _
  rw [Submodule.map_comap_subtype, inf_eq_right.mpr graded]

theorem presentedSpan_in_J {d : ℕ} (top : H Vars K d →ₗ[K] K)
    (E : Submodule K (AlgebraOf top)) (s : ℕ) (squareZero : E * E = ⊥) :
    presentedSpan top E s ≤ imageIdeal (apolarIdeal top) (spanAnnihilator top E) s := by
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨F, rfl⟩ := gradeOfRepresentative_surjective top s u
  refine ⟨F, ?_, (gradeToQuotient_on_representative top (apolarIdeal top) le_rfl s F).symm⟩
  change F.val ∈ spanAnnihilator top E
  apply (mem_spanAnnihilator top E F.val).mpr
  intro w hw
  have v : quotientMap top F.val ∈ E := hu
  have killed := Submodule.mul_mem_mul v hw
  rwa [squareZero, Submodule.mem_bot] at killed

theorem presentedSpan_fixed_killed {d b : ℕ} (top : H Vars K d →ₗ[K] K)
    (E : Submodule K (AlgebraOf top)) (s : ℕ) (P : H Vars K b)
    (P_in_J : P.val ∈ spanAnnihilator top E) :
    presentedSpan top E s ≤ (mulOnQuotient (apolarIdeal top) P s).ker := by
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨F, rfl⟩ := gradeOfRepresentative_surjective top s u
  rw [gradeToQuotient_on_representative, LinearMap.mem_ker]
  change (Submodule.Quotient.mk (p := idealDegree (apolarIdeal top) (s + b)) (degreeShift P s F)) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  change P.val * F.val ∈ apolarIdeal top
  apply (quotientMap_zero_iff top _).mp
  rw [map_mul]
  exact (mem_spanAnnihilator top E P.val).mp P_in_J _ (show quotientMap top F.val ∈ E from hu)

/-- Ordinary first-half monotonicity in strictly smaller socle
degrees, the exact induction/minimal-counterexample premise. -/
def SmallerSocleMonotone (K : Type*) [Field K] (d : ℕ) : Prop :=
  ∀ {d' : ℕ}, d' < d → ∀ top' : H Vars K d' →ₗ[K] K, top' ≠ 0 →
    ∀ i j, i ≤ j → 2 * j ≤ d' →
      finrank K (quotientPiece (apolarIdeal top') i) ≤ finrank K (quotientPiece (apolarIdeal top') j)

theorem zero_apolar_rank {d : ℕ} (r : ℕ) :
    finrank K (quotientPiece (apolarIdeal (0 : H Vars K d →ₗ[K] K)) r) = 0 := by
  have whole : apolarIdeal (0 : H Vars K d →ₗ[K] K) = ⊤ := by
    apply top_unique
    intro F _
    change ∀ Q : MvPolynomial Vars K, extendTop (0 : H Vars K d →ₗ[K] K) (F * Q) = 0
    simp [extendTop]
  have fullGrade : idealDegree (⊤ : Ideal (MvPolynomial Vars K)) r = ⊤ := by
    ext F
    simp [idealDegree]
  change finrank K (H Vars K r ⧸ idealDegree (apolarIdeal (0 : H Vars K d →ₗ[K] K)) r) = 0
  rw [whole, fullGrade]
  exact Module.finrank_zero_of_subsingleton

theorem smaller_doubleColon_comparison {d b j : ℕ} (top : H Vars K d →ₗ[K] K)
    (P : H Vars K b) (positive : 0 < b) (enough : 2 * b ≤ d) (half : 2 * j ≤ d - 2 * b)
    (smaller : SmallerSocleMonotone K d) :
    (if b ≤ j then finrank K (quotientPiece (colonBy (colonBy (apolarIdeal top) P) P) (j - b)) else 0) ≤
      finrank K (quotientPiece (colonBy (colonBy (apolarIdeal top) P) P) j) := by
  apply doubleColon_lower_index_hilbert_le top P enough half
  intro r t order firstHalf
  by_cases zero : polarTop top (squareForm P) = 0
  · rw [zero, zero_apolar_rank, zero_apolar_rank]
  · exact smaller (by omega) _ zero r t order firstHalf

private def fourCoordinates : Vars ≃ Fin 4 := finSumFinEquiv

/-- Close the actual fixed branch from Eq. (11) on the original graded
ideal images. Nothing about the ranks of E or its colon kernel is
supplied separately. -/
theorem contradiction_of_actual_fixed_eq11 {d s b : ℕ} (top : H Vars K d →ₗ[K] K)
    (E : Submodule K (AlgebraOf top)) (graded : E ≤ grade top s)
    (squareZero : E * E = ⊥) (half : 2 * (s + 1) ≤ d)
    (P : H Vars K b) (nonzero : P.val ≠ 0) (positive : 0 < b)
    (small : 4 * b < d - s + 2) (P_in_J : P.val ∈ spanAnnihilator top E)
    (smaller : SmallerSocleMonotone K d)
    (Eq11 : ∀ l ≤ d - s, finrank K (imageIdeal (principal P) (spanAnnihilator top E) l) ≤
      (b + 1).choose 3) : False := by
  let J := spanAnnihilator top E
  have principalIn : principal P ≤ J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr P_in_J)
  have ranked : finrank K (quotientPiece J (d - s)) = finrank K (presentedSpan top E s) := by
    rw [complementary_hilbert_eq top E (by omega) graded, presentedSpan_rank top E s graded]
  have sub : presentedSpan top E s ≤ imageIdeal (apolarIdeal top) J s :=
    presentedSpan_in_J top E s squareZero
  have low := Eq11 (d - s) le_rfl
  have high := Eq11 s (by omega)
  by_cases below : s < b
  · exact contradiction_from_actual_fixed_surface_images_below fourCoordinates
      (apolarIdeal_homogeneous top) P nonzero positive small below principalIn (presentedSpan top E s)
      ranked sub high low
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, s = j + b := ⟨s - b, (Nat.sub_add_cancel (by omega)).symm⟩
    exact contradiction_from_actual_fixed_surface_images fourCoordinates
      (apolarIdeal_homogeneous top) P nonzero positive small (by omega)
      principalIn (presentedSpan top E (j + b)) ranked sub
      (presentedSpan_fixed_killed top E (j + b) P P_in_J) high low
      (smaller_doubleColon_comparison top P positive (by omega) (by omega) smaller)

section ActualFamily

open R401.ColexRealizationShadow GenericBinaryOrder RationalBinaryEquation
open SelectedFixedOrDominant FixedEquationSpecialization GenericChartRoot
open GenericPoweredFactors DominantRootDifferential

variable [CharZero K] {ι : Type*} [Fintype ι]

/-- The entire fixed branch for the original selected family: its
genuine fixed relation and apolar minimum on a nonempty graph open
lead to contradiction under exact smaller-socle monotonicity. -/
theorem contradiction_of_fixed_graph_open {d s b : ℕ} (top : H Vars K d →ₗ[K] K)
    (e : Basis ι K (AlgebraOf top)) (family : ι → MvPolynomial Chart K)
    (prior : ChartCoeffs K) (half : 2 * (s + 1) ≤ d)
    (uGrade : ∀ x : Chart → K, MvPolynomial.eval x prior ≠ 0 → evaluatedVector e family x ∈ grade top s)
    (cuts : ∀ x : Chart → K, MvPolynomial.eval x prior ≠ 0 →
      ∀ j, evaluatedVector e family x * chartForms top (annihilatorForm x j) = 0)
    (squareZero : (selectedSpan top e family prior) * (selectedSpan top e family prior) = ⊥)
    (P : H Vars K b) (nonzero : P.val ≠ 0) (positive : 0 < b) (fits : b ≤ d - s)
    (small : 4 * b < d - s + 2) (P_in_J : P.val ∈ spanAnnihilator top (selectedSpan top e family prior))
    (smaller : SmallerSocleMonotone K d)
    (q : ChartCoeffs K) (q_ne : q ≠ 0)
    (opened : ∀ x : Chart → K, MvPolynomial.eval x q ≠ 0 → MvPolynomial.eval x prior ≠ 0)
    (onLine : ∀ x : Chart → K, MvPolynomial.eval x q ≠ 0 → (restrictDegree x b P).val ≠ 0)
    (minimal : ∀ x : Chart → K, MvPolynomial.eval x q ≠ 0 → ∀ {r : ℕ} (F : H (Fin 2) K r),
      r < b → F.val ∈ apolarIdeal (chartBinaryFamily top s e family x) → F.val = 0) : False := by
  have graded : selectedSpan top e family prior ≤ grade top s :=
    Submodule.span_le.mpr (by rintro _ ⟨x, hx, rfl⟩; exact uGrade x hx)
  exact contradiction_of_actual_fixed_eq11 top (selectedSpan top e family prior) graded squareZero half
    P nonzero positive small P_in_J smaller
    (imageIdeal_bound_for_original_J top e family prior P positive fits P_in_J q q_ne opened uGrade cuts onLine minimal)

set_option maxHeartbeats 600000 in
/-- An actual small-order minimal-dip family must have a dominant
irreducible factor of its original selected chart equation. The
fixed alternative is eliminated, not postulated away. -/
theorem original_chart_has_dominant_factor {d s b : ℕ} (top : H Vars K d →ₗ[K] K)
    (e : Basis ι K (AlgebraOf top)) (family : ι → MvPolynomial Chart K)
    (prior : ChartCoeffs K) (prior_ne : prior ≠ 0) (half : 2 * (s + 1) ≤ d)
    (uGrade : ∀ x : Chart → K, MvPolynomial.eval x prior ≠ 0 → evaluatedVector e family x ∈ grade top s)
    (cuts : ∀ x : Chart → K, MvPolynomial.eval x prior ≠ 0 →
      ∀ j, evaluatedVector e family x * chartForms top (annihilatorForm x j) = 0)
    (squareZero : (selectedSpan top e family prior) * (selectedSpan top e family prior) = ⊥)
    (positive : 0 < b) (fits : b ≤ d - s) (small : 4 * b < d - s + 2)
    (lineOfEquations : ∀ x : Chart → K, MvPolynomial.eval x prior ≠ 0 →
      finrank K (idealDegree (apolarIdeal (chartBinaryFamily top s e family x)) b) = 1)
    (minimal : ∀ x : Chart → K, MvPolynomial.eval x prior ≠ 0 → ∀ {r : ℕ} (F : H (Fin 2) K r),
      r < b → F.val ∈ apolarIdeal (chartBinaryFamily top s e family x) → F.val = 0)
    (smaller : SmallerSocleMonotone K d) :
    ∃ (R : Exponent (Fin 2) b → ChartCoeffs K) (opened : ChartCoeffs K),
      opened ≠ 0 ∧ selectedPolynomial R ≠ 0 ∧
      (∀ x : Chart → K, MvPolynomial.eval x opened ≠ 0 →
        MvPolynomial.eval x prior ≠ 0 ∧ equationAt b R x ≠ 0 ∧
          K ∙ equationAt b R x = idealDegree (apolarIdeal (chartBinaryFamily top s e family x)) b) ∧
      ∃ i : ↥(factorSupport (toFraction (selectedPolynomial R))),
        Function.Injective (((value i.val).comp toChart).comp (rename pointIndex)) := by
  obtain ⟨R, opened, opened_ne, p_ne, selected, dominant | fixed⟩ :=
    select_actual_fixed_or_dominant top s b e family prior prior_ne fits lineOfEquations uGrade cuts
  · exact ⟨R, opened, opened_ne, p_ne, selected, dominant⟩
  · obtain ⟨P, q, PN, q_ne, P_in_J, fixedOn⟩ := fixed
    let both := q * opened
    have both_ne : both ≠ 0 := mul_ne_zero q_ne opened_ne
    have two (x : Chart → K) (hx : MvPolynomial.eval x both ≠ 0) :
        MvPolynomial.eval x q ≠ 0 ∧ MvPolynomial.eval x opened ≠ 0 := by
      have product : MvPolynomial.eval x q * MvPolynomial.eval x opened ≠ 0 := by
        simpa only [both, map_mul] using hx
      exact ⟨left_ne_zero_of_mul product, right_ne_zero_of_mul product⟩
    have priorOpen (x : Chart → K) (hx : MvPolynomial.eval x both ≠ 0) :
        MvPolynomial.eval x prior ≠ 0 := (fixedOn x (two x hx).1).1
    exfalso
    refine contradiction_of_fixed_graph_open top e family prior half uGrade cuts squareZero P PN positive
      fits small P_in_J smaller both both_ne priorOpen ?_ (fun x hx => minimal x (priorOpen x hx))
    intro x hx
    obtain ⟨a, a_ne, same⟩ := (fixedOn x (two x hx).1).2
    rw [same]
    change a • (equationAt b R x).val ≠ 0
    exact smul_ne_zero a_ne (fun zero => (selected x (two x hx).2).2.1 (Subtype.ext zero))

end ActualFamily

end

end KiwiLean.R402.FixedSurfaceBranchClosed
