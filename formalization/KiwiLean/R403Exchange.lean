import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# R403 §3: exchange of projections across a common summand

From the two norm bounds in (3), we prove the partial isometry and commutant
assertion in (4). This is operator algebra, independent of how (3) is obtained.
In particular this file does not infer a direct-integral decomposition.

The lift from M to P can be written P(I - M + P)⁻¹M. Compress the two lifts
to obtain inverse maps U, W after removing C. Then U√(WW*) is the desired
partial isometry. This formula never inverts an operator on a varying subspace.
-/

open scoped Ring
noncomputable section
namespace KiwiLean.R403

section Lift

variable {R : Type*} [NormedRing R] {P Q M X : R}

/-- The lift from the range of M to that of P, zero on ker M. -/
def transfer (P M : R) : R := P * (1 - (M - P))⁻¹ʳ * M

lemma transfer_right (hM : M * M = M) : transfer P M * M = transfer P M := by
  unfold transfer
  rw [mul_assoc, hM]

lemma transfer_left (hP : P * P = P) : P * transfer P M = transfer P M := by
  unfold transfer
  rw [← mul_assoc, ← mul_assoc, hP]

variable [CompleteSpace R]

lemma transfer_projects (hM : M * M = M) (h : ‖P - M‖ < 1) : M * transfer P M = M := by
  have heq : M * (1 - (M - P)) = M * P := by
    rw [mul_sub, mul_one, mul_sub, hM, sub_sub_cancel]
  rw [norm_sub_rev] at h
  unfold transfer
  rw [← mul_assoc, ← mul_assoc, ← heq, mul_assoc M,
    Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one h), mul_one, hM]

lemma transfer_fixes (hP : P * P = P) (hM : M * M = M) (h : ‖P - M‖ < 1) :
    transfer P M * P = P := by
  apply (isUnit_one_sub_of_norm_lt_one h).mul_left_cancel
  rw [sub_mul, one_mul, sub_mul, ← mul_assoc P, transfer_left hP,
    ← mul_assoc M, transfer_projects hM h, sub_sub_cancel,
    sub_mul, one_mul, sub_mul, hP, sub_sub_cancel]

lemma commute_transfer (h : ‖P - M‖ < 1) (hP : Commute X P) (hM : Commute X M) :
    Commute X (transfer P M) := by
  rw [norm_sub_rev] at h
  have hunit := isUnit_one_sub_of_norm_lt_one h
  have heq := (Commute.one_right X).sub_right (hM.sub_right hP)
  refine (hP.mul_right ?_).mul_right hM
  apply hunit.mul_left_cancel
  rw [← mul_assoc, ← heq.eq, mul_assoc, Ring.mul_inverse_cancel _ hunit, mul_one,
    ← mul_assoc, Ring.mul_inverse_cancel _ hunit, one_mul]

end Lift

section Corners

variable {R : Type*} [CStarAlgebra R] {C A D M : R}

/-- A transfer compressed to the complement of C on either side. -/
def corner (C A D M : R) : R := D * transfer (C + D) M * A

lemma corner_left (hD : IsStarProjection D) : D * corner C A D M = corner C A D M := by
  unfold corner
  rw [← mul_assoc, ← mul_assoc, hD.isIdempotentElem.eq]

lemma commute_corner {X : R} (h : ‖C + D - M‖ < 1)
    (hQ : Commute X (C + D)) (hM : Commute X M) (hA : Commute X A) (hD : Commute X D) :
    Commute X (corner C A D M) :=
  (hD.mul_right (commute_transfer h hQ hM)).mul_right hA

/-- After removing the shared subspace, the two compressions are still
inverses. No orthogonality between A and D is required. -/
theorem corner_inverse (hC : IsStarProjection C) (hA : IsStarProjection A)
    (hD : IsStarProjection D) (hM : IsStarProjection M)
    (hCA : C * A = 0) (hCD : C * D = 0)
    (hP : ‖C + A - M‖ < 1) (hQ : ‖C + D - M‖ < 1) :
    corner C D A M * corner C A D M = A := by
  let L := transfer (C + A) M
  let R' := transfer (C + D) M
  have hAC : A * C = 0 := by
    simpa only [star_mul, hC.isSelfAdjoint.star_eq, hA.isSelfAdjoint.star_eq, star_zero]
      using congrArg star hCA
  have hLP : L * (C + A) = C + A :=
    transfer_fixes (hC.add hA hCA).isIdempotentElem.eq hM.isIdempotentElem.eq hP
  have hQR : (C + D) * R' = R' := transfer_left (hC.add hD hCD).isIdempotentElem.eq
  have hlr : L * R' = L := by
    have hl : L * M = L := transfer_right hM.isIdempotentElem.eq
    have hr : M * R' = M := transfer_projects hM.isIdempotentElem.eq hQ
    exact (by rw [← hl, mul_assoc, hr])
  have hpc : (C + A) * C = C := by rw [add_mul, hC.isIdempotentElem.eq, hAC, add_zero]
  have hpa : (C + A) * A = A := by rw [add_mul, hCA, zero_add, hA.isIdempotentElem.eq]
  have hlc : L * C = C := by
    calc
      _ = L * ((C + A) * C) := by rw [hpc]
      _ = _ := by rw [← mul_assoc, hLP, hpc]
  have hla : L * A = A := by
    calc
      _ = L * ((C + A) * A) := by rw [hpa]
      _ = _ := by rw [← mul_assoc, hLP, hpa]
  have hdr : D * R' = R' - C * R' := by
    rw [add_mul] at hQR
    exact eq_sub_of_add_eq' hQR
  change A * L * D * (D * R' * A) = A
  calc
    _ = A * L * (D * D) * R' * A := by simp only [mul_assoc]
    _ = A * L * (D * R') * A := by rw [hD.isIdempotentElem.eq, mul_assoc (A * L)]
    _ = A := by
      rw [hdr, mul_sub, mul_assoc A L R', hlr, ← mul_assoc (A * L) C,
        mul_assoc A L C, hlc, hAC, zero_mul, sub_zero, mul_assoc, hla, hA.isIdempotentElem.eq]

#print axioms corner_inverse

variable [PartialOrder R] [StarOrderedRing R]

/-- A polar factor expressed through the inverse on the complementary corner. -/
def polar (U W : R) : R := U * CFC.sqrt (W * star W)

lemma commute_polar {X U W : R} (hU : Commute X U) (hW : Commute X W)
    (hW' : Commute X (star W)) : Commute X (polar U W) :=
  hU.mul_right (((hW.mul_right hW').symm.cfcₙ_nnreal NNReal.sqrt).symm)

theorem polar_projections {U W : R} (hA : IsStarProjection A) (hD : IsStarProjection D)
    (hwu : W * U = A) (huw : U * W = D) (hdu : D * U = U) :
    star (polar U W) * polar U W = A ∧ polar U W * star (polar U W) = D := by
  let B := CFC.sqrt (W * star W)
  have hB : star B = B := (CFC.sqrt_nonneg _).star_eq
  have hBB : B * B = W * star W := CFC.sqrt_mul_sqrt_self _ (mul_star_self_nonneg _)
  have hdu' : star U * D = star U := by
    simpa only [star_mul, hD.isSelfAdjoint.star_eq] using congrArg star hdu
  have hinv : star U * U * (W * star W) = A := by
    calc
      _ = star U * (U * W) * star W := by simp only [mul_assoc]
      _ = _ := by rw [huw, hdu', ← star_mul, hwu, hA.isSelfAdjoint.star_eq]
  have hinv' : W * star W * (star U * U) = A := by
    simpa only [star_mul, star_star, hA.isSelfAdjoint.star_eq] using congrArg star hinv
  have hcomm : Commute (W * star W) (star U * U) := hinv'.trans hinv.symm
  have hroot : Commute B (star U * U) := hcomm.cfcₙ_nnreal NNReal.sqrt
  change star (U * B) * (U * B) = A ∧ U * B * star (U * B) = D
  rw [star_mul, hB]
  constructor
  · calc
      _ = B * (star U * U) * B := by simp only [mul_assoc]
      _ = _ := by rw [hroot.eq, mul_assoc (star U * U), hBB, hinv]
  · calc
      _ = U * (B * B) * star U := by simp only [mul_assoc]
      _ = U * W * star (U * W) := by rw [hBB, star_mul]; simp only [mul_assoc]
      _ = D := by rw [huw, hD.isSelfAdjoint.star_eq, hD.isIdempotentElem.eq]

/-- R403, equation (4), including the commutation assertion. This abstract
C⋆-algebra result requires only a common orthogonal summand and the two
strict distance bounds from (3). The commuting test element need not be
self-adjoint. -/
theorem projection_exchange (hC : IsStarProjection C) (hA : IsStarProjection A)
    (hD : IsStarProjection D) (hM : IsStarProjection M)
    (hCA : C * A = 0) (hCD : C * D = 0)
    (hP : ‖C + A - M‖ < 1) (hQ : ‖C + D - M‖ < 1) :
    ∃ V : R, star V * V = A ∧ V * star V = D ∧
      ∀ X : R, Commute X M → Commute X (C + A) → Commute X (C + D) →
        Commute X A → Commute X D → Commute X V := by
  have h₁ := corner_inverse hC hA hD hM hCA hCD hP hQ
  have h₂ := corner_inverse hC hD hA hM hCD hCA hQ hP
  obtain ⟨hl, hr⟩ := polar_projections hA hD h₁ h₂ (corner_left hD)
  refine ⟨_, hl, hr, ?_⟩
  intro X hxM hxP hxQ hxA hxD
  have hstar {Y : R} (hY : IsStarProjection Y) (h : Commute X Y) : Commute (star X) Y :=
    Commute.star_left (by rw [hY.isSelfAdjoint.star_eq]; exact h)
  exact commute_polar (commute_corner hQ hxQ hxM hxA hxD)
    (commute_corner hP hxP hxM hxD hxA)
    (Commute.star_right (commute_corner hP (hstar (hC.add hA hCA) hxP)
      (hstar hM hxM) (hstar hD hxD) (hstar hA hxA)))

end Corners

/-- Hilbert space specialization with the common γ of (3). -/
theorem hilbert_projection_exchange
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C A D M : H →L[ℂ] H} {γ : ℝ} (hlt : γ < 1)
    (hC : IsStarProjection C) (hA : IsStarProjection A)
    (hD : IsStarProjection D) (hM : IsStarProjection M)
    (hCA : C * A = 0) (hCD : C * D = 0)
    (hP : ‖C + A - M‖ ≤ γ) (hQ : ‖C + D - M‖ ≤ γ) :
    ∃ V : H →L[ℂ] H, star V * V = A ∧ V * star V = D ∧
      ∀ X : H →L[ℂ] H, Commute X M → Commute X (C + A) → Commute X (C + D) →
        Commute X A → Commute X D → Commute X V :=
  projection_exchange hC hA hD hM hCA hCD (hP.trans_lt hlt) (hQ.trans_lt hlt)

#print axioms polar_projections
#print axioms projection_exchange
#print axioms hilbert_projection_exchange

end KiwiLean.R403
