module

public import KiwiLean.R402.FixedFlagRankPlacement

@[expose] public section

/-!
# R402 §5: transport the regular flag back to the original quotient

The selected flag is chosen using ranks in the original hypersurface
and its true plane quotient. The triangular coordinates identify those
rings with the explicit coordinate-cut model without changing grades.
A nonzero binary restriction gives actual regularity of both cuts,
and the transported grades agree with the previously selected rank
spaces.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedFlagTransport

open MvPolynomial
open FixedFlagAvoidance FixedFlagCoordinates FixedFlagRankPlacement
open FixedSurfaceCoordinateFlags FixedSurfaceHypersurfaceCut FixedSurfaceCutRanks
open GraphBinaryRestriction R401.ApolarTrace

noncomputable section

variable {K : Type*} [Field K]

/-- The coordinate equivalence of the actual principal hypersurface rings. -/
def hypersurfaceFlagEquiv {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (z : LineParameters K) : RingOf P ≃ₐ[K] RingOf (flagEquation a z P) :=
  Ideal.quotientEquivAlg (Ideal.span {P.val}) (Ideal.span {(flagEquation a z P).val})
    (flagEquiv a z) (by rw [Ideal.map_span, Set.image_singleton]; rfl)

@[simp] theorem hypersurfaceFlagEquiv_mk {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (z : LineParameters K) (F : MvPolynomial AmbientVars K) :
    hypersurfaceFlagEquiv P a z (hypersurfaceMk P F) = hypersurfaceMk (flagEquation a z P) (flagEquiv a z F) := rfl

theorem hypersurfaceFlagEquiv_grade {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (z : LineParameters K) (d : ℤ) (v : RingOf P) :
    hypersurfaceFlagEquiv P a z v ∈ hypersurfaceGrade (flagEquation a z P) d ↔
      v ∈ hypersurfaceGrade P d := by
  by_cases negative : d < 0
  · rw [hypersurfaceGrade_negative _ _ negative, hypersurfaceGrade_negative _ _ negative,
      Submodule.mem_bot, Submodule.mem_bot, map_eq_zero_iff _ (hypersurfaceFlagEquiv P a z).injective]
  have nonnegative := Int.not_lt.mp negative
  rw [hypersurfaceGrade_nonnegative _ _ nonnegative, hypersurfaceGrade_nonnegative _ _ nonnegative]
  constructor
  · rintro ⟨F, hF, same⟩
    refine ⟨(flagEquiv a z).symm F, flagEquiv_symm_grade a z hF, ?_⟩
    apply (hypersurfaceFlagEquiv P a z).injective
    change hypersurfaceFlagEquiv P a z (hypersurfaceMk P ((flagEquiv a z).symm F)) = _
    rw [hypersurfaceFlagEquiv_mk, AlgEquiv.apply_symm_apply]
    exact same
  · rintro ⟨F, hF, rfl⟩
    exact ⟨flagEquiv a z F, flagEquiv_grade a z hF, (hypersurfaceFlagEquiv_mk P a z F).symm⟩

@[simp] theorem hypersurfaceFlagEquiv_first {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (z : LineParameters K) :
    hypersurfaceFlagEquiv P a z (firstElement P a) = coordinateElement (flagEquation a z P) := by
  rw [firstElement, hypersurfaceFlagEquiv_mk, flagEquiv_planeForm]

/-- The actual original plane quotient is identified with the chosen
coordinate cut of the transported equation. -/
def planeFlagEquiv {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K) (z : LineParameters K) :
    CutAlgebra (firstElement P a) ≃ₐ[K] CutAlgebra (coordinateElement (flagEquation a z P)) :=
  Ideal.quotientEquivAlg (Ideal.span {firstElement P a})
    (Ideal.span {coordinateElement (flagEquation a z P)}) (hypersurfaceFlagEquiv P a z) (by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun v => Ideal.span {v}) (hypersurfaceFlagEquiv_first P a z).symm)

@[simp] theorem planeFlagEquiv_mk {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (z : LineParameters K) (v : RingOf P) :
    planeFlagEquiv P a z (planeMk P a v) =
      (Ideal.Quotient.mkₐ K (Ideal.span {coordinateElement (flagEquation a z P)}))
        (hypersurfaceFlagEquiv P a z v) := rfl

@[simp] theorem planeFlagEquiv_second {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (z : LineParameters K) :
    planeFlagEquiv P a z (secondElement P a z) = secondCoordinate (flagEquation a z P) := by
  rw [secondElement, planeFlagEquiv_mk, hypersurfaceFlagEquiv_mk, flagEquiv_lineForm]
  rfl

/-- Identify the original plane quotient directly with its smaller polynomial ring. -/
def planeNormalized {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K) (z : LineParameters K) :
    CutAlgebra (firstElement P a) ≃ₐ[K] RingOf (restrictEquation (flagEquation a z P)) :=
  (planeFlagEquiv P a z).trans (coordinateEquiv (flagEquation a z P))

theorem planeNormalized_read {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (z : LineParameters K) (F : MvPolynomial AmbientVars K) :
    planeNormalized P a z (planeMk P a (hypersurfaceMk P F)) =
      hypersurfaceMk (restrictEquation (flagEquation a z P)) (dropCoordinate (flagEquiv a z F)) := by
  change coordinateEquiv (flagEquation a z P)
    (planeFlagEquiv P a z (planeMk P a (hypersurfaceMk P F))) = _
  rw [planeFlagEquiv_mk, hypersurfaceFlagEquiv_mk]
  exact coordinateEquiv_mk (flagEquation a z P) (flagEquiv a z F)

/-- The projected original plane grade agrees with the grade of the
smaller polynomial quotient. The reverse direction reinserts the
omitted variable by the grade-preserving section. -/
theorem planeNormalized_grade {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (z : LineParameters K) (d : ℤ) (v : CutAlgebra (firstElement P a)) :
    planeNormalized P a z v ∈ hypersurfaceGrade (restrictEquation (flagEquation a z P)) d ↔
      v ∈ planeGrade P a d := by
  by_cases negative : d < 0
  · rw [planeGrade, hypersurfaceGrade_negative _ _ negative, hypersurfaceGrade_negative _ _ negative,
      Submodule.map_bot, Submodule.mem_bot, Submodule.mem_bot, map_eq_zero_iff _ (planeNormalized P a z).injective]
  have nonnegative := Int.not_lt.mp negative
  constructor
  · intro fromSmall
    rw [hypersurfaceGrade_nonnegative _ _ nonnegative] at fromSmall
    obtain ⟨F, hF, same⟩ := fromSmall
    let lift := (flagEquiv a z).symm (rename some F)
    refine ⟨hypersurfaceMk P lift, ?_, ?_⟩
    · rw [hypersurfaceGrade_nonnegative _ _ nonnegative]
      exact ⟨lift, flagEquiv_symm_grade a z
        ((show F.IsHomogeneous _ from hF).rename_isHomogeneous), rfl⟩
    · apply (planeNormalized P a z).injective
      change planeNormalized P a z (planeMk P a (hypersurfaceMk P lift)) = _
      rw [planeNormalized_read, show flagEquiv a z lift = rename some F from AlgEquiv.apply_symm_apply _ _,
        dropCoordinate_rename]
      exact same
  · rintro ⟨u, hu, rfl⟩
    rw [hypersurfaceGrade_nonnegative _ _ nonnegative] at hu ⊢
    obtain ⟨F, hF, rfl⟩ := hu
    exact ⟨dropCoordinate (flagEquiv a z F), dropCoordinate_isHomogeneous (flagEquiv_grade a z hF),
      (planeNormalized_read P a z F).symm⟩

/-- The whole original two-cut quotient is the genuine binary chart. -/
def binaryFlagEquiv {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K) (z : LineParameters K) :
    CutAlgebra (secondElement P a z) ≃ₐ[K] RingOf (binaryEquation (flagEquation a z P)) :=
  (Ideal.quotientEquivAlg (Ideal.span {secondElement P a z})
    (Ideal.span {secondCoordinate (flagEquation a z P)}) (planeFlagEquiv P a z) (by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun v => Ideal.span {v}) (planeFlagEquiv_second P a z).symm)).trans
    (binaryChart (flagEquation a z P))

@[simp] theorem binaryFlagEquiv_mk {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (z : LineParameters K) (v : CutAlgebra (firstElement P a)) :
    binaryFlagEquiv P a z ((Ideal.Quotient.mkₐ K (Ideal.span {secondElement P a z})) v) =
      binaryChart (flagEquation a z P)
        ((Ideal.Quotient.mkₐ K (Ideal.span {secondCoordinate (flagEquation a z P)}))
          (planeFlagEquiv P a z v)) := rfl

theorem binaryFlagEquiv_read {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (z : LineParameters K) (F : MvPolynomial AmbientVars K) :
    binaryFlagEquiv P a z ((Ideal.Quotient.mkₐ K (Ideal.span {secondElement P a z}))
      (planeMk P a (hypersurfaceMk P F))) =
        hypersurfaceMk (binaryEquation (flagEquation a z P)) (restrictToGraph (flagPoint a z) F) := by
  rw [binaryFlagEquiv_mk, planeFlagEquiv_mk, hypersurfaceFlagEquiv_mk]
  change binaryChart (flagEquation a z P)
    ((Ideal.Quotient.mkₐ K (Ideal.span {secondCoordinate (flagEquation a z P)}))
      (toCoordinateCut (flagEquation a z P) (flagEquiv a z F))) = _
  rw [binaryChart_mk_mk, flagEquiv_binary]

/-- The first regular homogeneous cut on the original ring, transported
from actual coordinate data once the original binary restriction is known
nonzero. -/
def originalFirstCut {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (z : LineParameters K) (nonzero : (binaryEquation (flagEquation a z P)).val ≠ 0) :
    HomogeneousCut (K := K) (firstElement P a) :=
  transportCut (hypersurfaceFlagEquiv P a z) (firstElement P a)
    (castCut (hypersurfaceFlagEquiv_first P a z) (chartFirstCut (flagEquation a z P) nonzero))

/-- The second regular cut in the original plane quotient. -/
def originalSecondCut {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (z : LineParameters K) (nonzero : (binaryEquation (flagEquation a z P)).val ≠ 0) :
    HomogeneousCut (K := K) (secondElement P a z) :=
  transportCut (planeFlagEquiv P a z) (secondElement P a z)
    (castCut (planeFlagEquiv_second P a z) (chartSecondCut (flagEquation a z P) nonzero))

theorem originalFirstCut_grade {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (z : LineParameters K) (nonzero : (binaryEquation (flagEquation a z P)).val ≠ 0) :
    (originalFirstCut P a z nonzero).grade = hypersurfaceGrade P := by
  funext d
  simp only [originalFirstCut, transportCut, castCut_grade]
  ext v
  exact hypersurfaceFlagEquiv_grade P a z d v

theorem originalSecondCut_grade {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (z : LineParameters K) (nonzero : (binaryEquation (flagEquation a z P)).val ≠ 0) :
    (originalSecondCut P a z nonzero).grade = planeGrade P a := by
  funext d
  simp only [originalSecondCut, transportCut, castCut_grade, chartSecondGrade]
  ext v
  exact planeNormalized_grade P a z d v

theorem originalFlag_grade_transfer {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (z : LineParameters K) (nonzero : (binaryEquation (flagEquation a z P)).val ≠ 0)
    (T : Submodule K (RingOf P)) (l j : ℕ) (hj : j ≤ l) :
    cutImage (originalFirstCut P a z nonzero) T l j ≤ (originalSecondCut P a z nonzero).grade (l - j : ℕ) := by
  rw [originalSecondCut_grade, ← preselectedCutImage_eq P a _ (originalFirstCut_grade P a z nonzero)]
  rw [preselectedCutImage, planeGrade, show ((l - j : ℕ) : ℤ) = (l : ℤ) - j by omega]
  exact Submodule.map_mono inf_le_left

theorem binaryFlagEquiv_preserves_grade {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (z : LineParameters K) (nonzero : (binaryEquation (flagEquation a z P)).val ≠ 0) (d : ℤ)
    (v : CutAlgebra (firstElement P a)) (vIn : v ∈ (originalSecondCut P a z nonzero).grade d) :
    binaryFlagEquiv P a z ((Ideal.Quotient.mkₐ K (Ideal.span {secondElement P a z})) v) ∈
      hypersurfaceGrade (binaryEquation (flagEquation a z P)) d := by
  rw [binaryFlagEquiv_mk]
  apply binaryChart_preserves_second_grade _ nonzero d
  simpa only [originalSecondCut, transportCut, castCut_grade, Submodule.mem_comap, AlgEquiv.toLinearMap_apply] using vIn

end

end KiwiLean.R402.FixedFlagTransport
