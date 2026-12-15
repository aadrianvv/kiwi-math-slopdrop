import KiwiLean.R402.FixedFlagAffineRead
import KiwiLean.R402.FixedSurfaceCoordinateBudget
import KiwiLean.R402.FixedEquationAnnihilator

/-!
# R402 §5: the actual Eq. (11) image bound without a supplied flag

Starting with a genuine fixed equation and an actual graph open, choose
simultaneous rank maxima, construct the regular cuts in the original
rings, and normalize the chosen binary line away from infinity.
All needed quotient reads, degree spaces and directional maxima are
constructed. The result bounds the original imageIdeal used in the
closing fixed-surface contradiction, not a stand-in rank.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedSurfaceActualImageBound

open MvPolynomial
open R401.ApolarTrace R401.ApolarAlgebra R401.InverseSystemQuotient
open FixedFlagAvoidance FixedFlagCoordinates FixedFlagRankPlacement FixedFlagTransport FixedFlagAffineRead
open FixedBinaryAffineChart FixedSurfaceCoordinateFlags FixedSurfaceCutRanks FixedSurfaceChartCutBound
open FixedSurfaceHypersurfaceCut FixedSurfaceLineTrace FixedSurfaceRankBudget FixedSurfaceCoordinateBudget
open FixedSurfacePrincipalSequence FixedEquationAnnihilator
open GraphBinaryRestriction GrassmannianSquareZero PolynomialOpenSpan ApolarChartFamily SquareZeroHilbertBudget
open scoped Polynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 600000 in
/-- Equation (11) on every original grade through k. No regular flag,
maximum-rank comparison, affine chart, or multiplication inclusion is
an input. The data are just the genuine apolar restrictions on the
specified actual graph open. -/
theorem imageIdeal_bound_from_graph_open {b k : ℕ} (P : H AmbientVars K b)
    (positive : 0 < b) (fits : b ≤ k) (J : Ideal (MvPolynomial AmbientVars K))
    (q : MvPolynomial Chart K) (q_ne : q ≠ 0) (G : (Chart → K) → (H (Fin 2) K k →ₗ[K] K))
    (restriction_nonzero : ∀ x : Chart → K, MvPolynomial.eval x q ≠ 0 →
      (restrictDegree x b P).val ≠ 0)
    (restriction_apolar : ∀ x : Chart → K, MvPolynomial.eval x q ≠ 0 →
      (restrictDegree x b P).val ∈ apolarIdeal (G x))
    (binaryMinimum : ∀ x : Chart → K, MvPolynomial.eval x q ≠ 0 →
      ∀ {r : ℕ} (F : H (Fin 2) K r), r < b → F.val ∈ apolarIdeal (G x) → F.val = 0)
    (J_restrict : ∀ x : Chart → K, MvPolynomial.eval x q ≠ 0 →
      ∀ l ≤ k, ∀ F : H AmbientVars K l, F.val ∈ J → (restrictDegree x l F).val ∈ apolarIdeal (G x)) :
    ∀ l ≤ k, Module.finrank K (imageIdeal (principal P) J l) ≤ (b + 1).choose 3 := by
  let T : ℕ → Submodule K (RingOf P) := hypersurfaceIdealImage P J
  obtain ⟨a, z, openFlag, outerMaximum, innerMaximum⟩ := exists_actual_rank_maximal_flag P T k q q_ne
  let x := flagPoint a z
  let old := oldBinary P a z
  have old_eq : old = restrictDegree x b P := binaryEquation_flagEquation a z P
  have old_ne : old.val ≠ 0 := by
    rw [old_eq]
    exact restriction_nonzero x openFlag
  have oldAp : old.val ∈ apolarIdeal (G x) := by
    rw [old_eq]
    exact restriction_apolar x openFlag
  obtain ⟨c, full, lc⟩ := exists_full_degree_chart old old_ne
  let new := normalizedFlagBinary P a z c
  let p := dehom new.val
  let H := movedTrace c (G x)
  have monic : p.Monic := monicBinary_monic _ lc
  have degree : p.natDegree = b := (monicBinary_degree _ lc).trans full
  have pos : 0 < p.natDegree := degree.symm ▸ positive
  have enough : p.natDegree ≤ k + 1 := by omega
  have movedAp : ((changeBinaryDegree c b) old).val ∈ apolarIdeal H :=
    (movedTrace_apolar_iff c (G x) fits old).mpr oldAp
  have normAp : new.val ∈ apolarIdeal H := by
    change _ • ((changeBinaryDegree c b) old).val ∈ _
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact Ideal.mul_mem_left _ _ movedAp
  let first := originalFirstCut P a z old_ne
  let second := originalSecondCut P a z old_ne
  let chart := affineFlagEquiv P a z c lc
  intro l hl
  have rankBound : Module.finrank K (T l) ≤ (p.natDegree + 1).choose 3 := by
    have gradedFirst : T l ≤ first.grade l := by
      change T l ≤ (originalFirstCut P a z old_ne).grade l
      rw [originalFirstCut_grade]
      exact hypersurfaceIdealImage_graded P J l
    refine fixedSurface_image_rank_bound first second (T l) l k b hl gradedFirst
      (originalFlag_grade_transfer P a z old_ne (T l) l)
      new p rfl degree monic pos enough H normAp
      (movedTrace_minimum c (G x) fits (binaryMinimum x openFlag))
      chart (affineFlagEquiv_graded P a z c lc old_ne) ?_
      (movedOuterDirection P c) (movedInnerDirection P a c)
      (movedOuterDegree P a z old_ne c) (movedInnerDegree P a z old_ne c)
      (affineFlag_read_direction P a z c lc 0 p rfl) (affineFlag_read_direction P a z c lc 1 p rfl)
      (affineFlag_read_direction P a z c lc 0 p rfl) (affineFlag_read_direction P a z c lc 1 p rfl) ?_ ?_
    · rintro _ ⟨F, hF, rfl⟩
      refine ⟨changeBinaryDegree c l (restrictDegree x l F),
        (movedTrace_apolar_iff c (G x) hl (restrictDegree x l F)).mpr (J_restrict x openFlag l hl F hF), ?_⟩
      exact (affineFlagEquiv_read P a z c lc F.val).symm
    · intro j hj i s
      exact first_moved_maximum P T a z old_ne l (j + 1) (outerMaximum l hl _ (by omega)) c i s
    · intro j hj i hi dir s
      exact second_moved_maximum P T a z old_ne l j (i + 1)
        (innerMaximum l hl j (hj.trans hl) (i + 1) (by omega)) c dir s
  rw [degree] at rankBound
  rwa [← hypersurfaceIdealImage_rank P J l]

/-- The original span annihilator supplies every apolar restriction,
so the genuine Eq. (11) needs only the nonzero fixed relation on the
actual graph open and minimality of that binary degree. -/
theorem imageIdeal_bound_for_original_J {d s b : ℕ} {ι : Type*} [Fintype ι]
    (top : H Vars K d →ₗ[K] K) (e : Module.Basis ι K (AlgebraOf top))
    (family : ι → MvPolynomial Chart K) (prior : MvPolynomial Chart K)
    (P : H Vars K b) (positive : 0 < b) (fits : b ≤ d - s)
    (P_in_J : P.val ∈ spanAnnihilator top (selectedSpan top e family prior))
    (q : MvPolynomial Chart K) (q_ne : q ≠ 0)
    (openIn : ∀ x : Chart → K, MvPolynomial.eval x q ≠ 0 → MvPolynomial.eval x prior ≠ 0)
    (uGrade : ∀ x : Chart → K, MvPolynomial.eval x prior ≠ 0 → evaluatedVector e family x ∈ grade top s)
    (cuts : ∀ x : Chart → K, MvPolynomial.eval x prior ≠ 0 →
      ∀ j, evaluatedVector e family x * chartForms top (annihilatorForm x j) = 0)
    (restriction_nonzero : ∀ x : Chart → K, MvPolynomial.eval x q ≠ 0 →
      (restrictDegree x b P).val ≠ 0)
    (binaryMinimum : ∀ x : Chart → K, MvPolynomial.eval x q ≠ 0 →
      ∀ {r : ℕ} (F : H (Fin 2) K r), r < b →
        F.val ∈ apolarIdeal (binaryInverseForm top s (evaluatedVector e family x)) → F.val = 0) :
    ∀ l ≤ d - s, Module.finrank K
      (imageIdeal (principal P) (spanAnnihilator top (selectedSpan top e family prior)) l) ≤ (b + 1).choose 3 := by
  let J := spanAnnihilator top (selectedSpan top e family prior)
  let G (x : Chart → K) := binaryInverseForm top s (evaluatedVector e family x)
  refine imageIdeal_bound_from_graph_open P positive fits J q q_ne G restriction_nonzero ?_
    binaryMinimum ?_
  · intro x hx
    have old := openIn x hx
    exact restriction_mem_apolar_of_spanAnnihilator top e family prior x old fits
      (uGrade x old) (cuts x old) P P_in_J
  · intro x hx l hl F hF
    have old := openIn x hx
    exact restriction_mem_apolar_of_spanAnnihilator top e family prior x old hl
      (uGrade x old) (cuts x old) F hF

end

end KiwiLean.R402.FixedSurfaceActualImageBound
