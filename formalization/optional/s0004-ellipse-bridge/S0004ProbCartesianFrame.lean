import S0004ProbNormalization

/-! Literal Cartesian statement of the manuscript's inequality. Equality is
expressed with Mathlib's ordinary `AffineEquiv`, not a campaign-specific
ellipse predicate or affine parameter frame. -/
namespace KiwiLean.S0004.Global
open AFEquality MeasureTheory Filter Set Metric Chords
open scoped ENNReal
open KiwiLean.S0004.IID
noncomputable section

abbrev standardFrame := LinearIsometryEquiv.refl ℝ Plan
private abbrev X0 := coords standardFrame
private abbrev C0 := X0.toLinearEquiv.toAffineEquiv

lemma chart_unitDisk : (chartBody standardFrame unitDisk:Set Cart)=cartDisk 1 := by
  ext p; constructor
  · rintro ⟨z,hz,rfl⟩
    change (X0 z).1^2+(X0 z).2^2≤(1:ℝ)^2
    rw [coords_norm];exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz) 2
  · intro hp; refine ⟨X0.symm p,?_,X0.apply_symm_apply p⟩
    change X0.symm p∈closedBall (0:Plan) 1
    rw [mem_closedBall_zero_iff,←sq_le_sq₀ (norm_nonneg _) zero_le_one,←coords_norm standardFrame,X0.apply_symm_apply]
    exact hp

private def fullAffine (P:AffParam) (hp:P.1.det≠0) : Plan≃ᵃ[ℝ]Plan := by
  let E:Plan≃ₜPlan:=(P.1.toContinuousLinearEquivOfDetNeZero hp).toHomeomorph.trans (Homeomorph.addRight P.2)
  exact AffineEquiv.ofBijective (φ:=affMap P) E.bijective

lemma isEllipse_cart (K:PlanBody) : IsEllipse K ↔
    ∃A:Cart≃ᵃ[ℝ]Cart, A '' (chartBody standardFrame K:Set Cart)=cartDisk 1 := by
  constructor
  · rintro ⟨P,hp,hK⟩
    let A:Cart≃ᵃ[ℝ]Cart:=(C0.symm.trans (fullAffine P hp)).trans C0
    refine ⟨A,?_⟩
    have he: A '' (chartBody standardFrame K:Set Cart)=(chartBody standardFrame (affImage P K):Set Cart) := by
      change A '' (X0 '' (K:Set Plan))=X0 '' (affApply P '' (K:Set Plan))
      rw [Set.image_image,Set.image_image]
      congr 1; funext p
      change C0 (fullAffine P hp (C0.symm (C0 p))) = C0 (affApply P p)
      rw [C0.symm_apply_apply]; rfl
    rw [he,hK,chart_unitDisk]
  · rintro ⟨A,ha⟩
    let F:Plan≃ᵃ[ℝ]Plan:=(C0.trans A).trans C0.symm
    let P:AffParam:=((F.linear:Plan→ₗ[ℝ]Plan).toContinuousLinearMap,F 0)
    have cp (x:Plan) : affApply P x=F x := (congrFun F.toAffineMap.decomp x).symm
    have hn:P.1.det≠0:=by change LinearMap.det (F.linear:Plan→ₗ[ℝ]Plan)≠0; rw [←LinearEquiv.coe_det]; exact F.linear.det.ne_zero
    refine ⟨P,hn,?_⟩
    apply SetLike.ext';apply X0.injective.image_injective
    change X0 '' (affApply P '' (K:Set Plan))=(chartBody standardFrame unitDisk:Set Cart)
    rw [chart_unitDisk,←ha]
    change X0 '' (affApply P '' (K:Set Plan))=A '' (X0 '' (K:Set Plan))
    rw [Set.image_image,Set.image_image]; congr 1; funext x
    change C0 (affApply P x) = A (C0 x)
    rw [cp]; exact C0.apply_symm_apply _

#print axioms chart_unitDisk
#print axioms isEllipse_cart
end
end KiwiLean.S0004.Global
