import KiwiLean.R403PlaneMass
import KiwiLean.R403FieldTrace

/-!
# R403 §6: area balance from the §4 operator data

The two trace integrals are finite by compactness, independently of any
comparison of the areas. After restricting the exchange to the normal
invariant subspace, the twisted trace bounds one patch by the opposite
one. Reversing the orientation gives equality, with no ergodicity assumption.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403

section Restriction

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma phase_contraction {U Q : H →L[ℂ] H} (hQ : IsStarProjection Q)
    (hU : U * star U = Q) {x : H} (hx : ‖x‖ = 1) : ‖U x‖ ≤ 1 := by
  have he : ‖Q‖ = ‖Q‖ * ‖Q‖ := by
    rw [← CStarRing.norm_star_mul_self, hQ.isSelfAdjoint.star_eq, hQ.isIdempotentElem.eq]
  have hq : ‖Q‖ ≤ 1 := by nlinarith [sq_nonneg (‖Q‖ - 1)]
  have hu : ‖U‖ * ‖U‖ ≤ 1 := by rw [← CStarRing.norm_self_mul_star, hU]; exact hq
  refine (U.le_opNorm x).trans ?_
  rw [hx, mul_one]
  nlinarith [sq_nonneg (‖U‖ - 1)]

/-- The adjoint of the restricted operator agrees with the ambient
adjoint because the range of the latter lies in the invariant subspace. -/
lemma restricted_adjoint {J : F →ₗᵢ[ℂ] H} {W : F →L[ℂ] F} {U V A D : H →L[ℂ] H}
    (hD : IsStarProjection D) (h₁ : star V * V = A) (h₂ : V * star V = D)
    (hA : ∀ x, A x = x → ∃ z, J z = x)
    (hW : ∀ z, J (W z) = (star U * V) (J z)) (v : F) :
    J (star W v) = star (star U * V) (J v) := by
  have hf : A * star V = star V := fixed_by_final hD
    (by rw [star_star, h₂]) (by rw [star_star, h₁])
  have he : A * star (star U * V) = star (star U * V) := by
    rw [star_mul, ← mul_assoc, hf]
  obtain ⟨z, hz⟩ := hA (star (star U * V) (J v)) (by rw [← mul_apply_eq_comp, he])
  rw [← hz]
  congr 1
  apply ext_inner_left ℂ
  intro b
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← J.inner_map_map (W b), ← J.inner_map_map b z, hW, hz,
    ContinuousLinearMap.star_eq_adjoint (star U * V), ContinuousLinearMap.adjoint_inner_right]

end Restriction

namespace Slab

section Opposite

variable {E L ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L] (S : Slab E L ι)

/-- Reverse the normal and move the origin to the other supporting plane. -/
def opposite (δ : E) : Slab E L ι where
  p := S.p + δ
  tangent := S.tangent
  height := -S.height
  parallel := fun s ↦ by simp [S.parallel]
  inward := by
    obtain ⟨d, hd⟩ := S.inward
    exact ⟨-d, by simpa using hd⟩
  width := S.width
  pos := S.pos
  wall := S.wall
  cap := fun i ↦ S.cap i - S.wall i δ
  transverse := S.transverse

lemma opposite_description {δ : E} (hδ : S.height δ = S.width) {K : Set E}
    (hs : S.ClosedDescription K) : (S.opposite δ).ClosedDescription K := by
  intro x
  change S.p + δ + x ∈ K ↔ 0 ≤ -S.height x ∧ -S.height x ≤ S.width ∧
    ∀ i, S.wall i x ≤ S.cap i - S.wall i δ
  rw [add_assoc, hs, map_add, hδ]
  constructor
  · rintro ⟨hl, hu, hc⟩
    refine ⟨by linarith, by linarith, fun i ↦ ?_⟩
    have h := hc i
    rw [map_add] at h
    linarith
  · rintro ⟨hl, hu, hc⟩
    refine ⟨by linarith, by linarith, fun i ↦ ?_⟩
    rw [map_add]
    linarith [hc i]

lemma opposite_patch (δ z : E) :
    (S.opposite δ).patchSet z = S.patchSet (z + δ) := by
  ext s
  change (∀ i, S.wall i (S.tangent s + z) < S.cap i - S.wall i δ) ↔
    ∀ i, S.wall i (S.tangent s + (z + δ)) < S.cap i
  simp only [← add_assoc, map_add, lt_sub_iff_add_lt]

end Opposite


variable {E L ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : Set E → H →L[ℂ] H}

/-- Inputs at the end of §4, for one orientation of the plane. F models
the normal invariant subspace, J its inclusion, v the constant section.
The two W columns need only be measurable: their integrability and the
adjoint compression formula are conclusions, not part of the data. -/
structure PlaneSystem (S : Slab E L ι) (P : Set E → H →L[ℂ] H)
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] where
  J : F →ₗᵢ[ℂ] H
  v : F
  unit : ‖v‖ = 1
  atom : P {0} (J v) = J v
  invariant : ∀ x, P (S.level 0) x = x ↔ ∃ z, J z = x
  U : H →L[ℂ] H
  phase : U * star U = P (S.level S.width)
  V : L → H →L[ℂ] H
  exchange : ∀ᵐ s, star (V s) * V s = P (S.face s 0) ∧
    V s * star (V s) = P (S.face s S.width)
  W : L → F →L[ℂ] F
  restricts : ∀ᵐ s, ∀ z, J (W s z) = (star U * V s) (J z)
  measurable : AEStronglyMeasurable (fun s ↦ W s v)
  adjoint_measurable : AEStronglyMeasurable (fun s ↦ star (W s) v)
  T : Lp F 2 (volume : Measure L) →L[ℂ] Lp F 2 (volume : Measure L)
  field : Trace.Decomposes T W
  covariance : Trace.Covariance T v

variable {S : Slab E L ι} [Finite ι] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]

/-- Passing the spectral calculation to the invariant Hilbert space. -/
theorem PlaneSystem.mass (B : PlaneSystem S P F) (hT : S.FullTangent)
    (hP : Spectral P) (hself : ∀ A, MeasurableSet A → IsSelfAdjoint (P A))
    {δ : E} (hδ : S.height δ = S.width) :
    (∫⁻ s, ENNReal.ofReal (‖B.W s B.v‖ ^ 2) = volume (S.patchSet 0)) ∧
    (∫⁻ s, ENNReal.ofReal (‖star (B.W s) B.v‖ ^ 2) =
      volume (S.patchSet δ) * ENNReal.ofReal (‖B.U (B.J B.v)‖ ^ 2)) := by
  have h := S.energies_as_areas volume hT hP hself
    ((B.J.norm_map _).trans B.unit) B.atom hδ B.phase B.exchange
  constructor
  · rw [← h.1]
    apply lintegral_congr_ae
    filter_upwards [B.restricts] with s hs
    rw [← hs, B.J.norm_map]
  · rw [← h.2]
    apply lintegral_congr_ae
    filter_upwards [B.exchange, B.restricts] with s he hs
    have hm := S.measurable_face s S.width
    have hd : IsStarProjection (P (S.face s S.width)) :=
      ⟨hP.idempotent hm, hself _ hm⟩
    have hA : ∀ x, P (S.face s 0) x = x → ∃ z, B.J z = x := by
      intro x hx
      apply (B.invariant x).mp
      have sub : S.face s 0 ⊆ S.level 0 := fun _ hθ ↦ hθ.1
      calc
        _ = P (S.level 0) (P (S.face s 0) x) := by rw [hx]
        _ = _ := by
          rw [hP.inter (S.measurable_level 0) (S.measurable_face s 0),
            Set.inter_eq_self_of_subset_right sub, hx]
    rw [← restricted_adjoint hd he.1 he.2 hA hs, B.J.norm_map]

/-- The mass ratio is computed, not bounded, before using contractivity. -/
theorem PlaneSystem.area_formula (B : PlaneSystem S P F) (hT : S.FullTangent)
    (hinj : Function.Injective S.tangent) {K : Set E} (hc : IsCompact K)
    (hs : S.ClosedDescription K) (hP : Spectral P)
    (hself : ∀ A, MeasurableSet A → IsSelfAdjoint (P A))
    {δ : E} (hδ : S.height δ = S.width) :
    volume (S.patchSet 0) = volume (S.patchSet δ) * ENNReal.ofReal (‖B.U (B.J B.v)‖ ^ 2) := by
  obtain ⟨h₁, h₂⟩ := B.mass hT hP hself hδ
  have hf := S.patch_finite volume hinj hc hs (δ := 0)
    (by simp) (by simpa using S.pos.le)
  have hg := S.patch_finite volume hinj hc hs (δ := δ) (S.pos.le.trans hδ.ge) hδ.le
  rw [← h₁, ← h₂]
  exact B.field.field_trace B.covariance B.measurable B.adjoint_measurable
    (h₁.trans_lt hf) (h₂.trans_lt (ENNReal.mul_lt_top hg ENNReal.ofReal_lt_top))

theorem PlaneSystem.area_le (B : PlaneSystem S P F) (hT : S.FullTangent)
    (hinj : Function.Injective S.tangent) {K : Set E} (hc : IsCompact K)
    (hs : S.ClosedDescription K) (hP : Spectral P)
    (hself : ∀ A, MeasurableSet A → IsSelfAdjoint (P A))
    {δ : E} (hδ : S.height δ = S.width) :
    volume (S.patchSet 0) ≤ volume (S.patchSet δ) := by
  have hm := S.measurable_level S.width
  have hq : IsStarProjection (P (S.level S.width)) := ⟨hP.idempotent hm, hself _ hm⟩
  have hu := phase_contraction hq B.phase ((B.J.norm_map _).trans B.unit)
  rw [B.area_formula hT hinj hc hs hP hself hδ]
  apply mul_le_of_le_one_right bot_le
  exact ENNReal.ofReal_le_one.mpr (by nlinarith [norm_nonneg (B.U (B.J B.v))])

#print axioms PlaneSystem.area_formula
#print axioms PlaneSystem.area_le

/-- Opposite open face patches have equal (tangential) Lebesgue measure.
The §4 operator data for both orientations are explicit hypotheses. -/
theorem area_balance {δ : E} (hδ : S.height δ = S.width)
    (B : PlaneSystem S P F) (B' : PlaneSystem (S.opposite δ) P F)
    (hT : S.FullTangent) (hinj : Function.Injective S.tangent)
    {K : Set E} (hc : IsCompact K) (hs : S.ClosedDescription K) (hP : Spectral P)
    (hself : ∀ A, MeasurableSet A → IsSelfAdjoint (P A)) :
    volume (S.patchSet 0) = volume (S.patchSet δ) := by
  refine le_antisymm (B.area_le hT hinj hc hs hP hself hδ) ?_
  have hT' : (S.opposite δ).FullTangent := by
    intro x hx
    exact hT x (by simpa [opposite] using hx)
  have he : (S.opposite δ).height (-δ) = (S.opposite δ).width := by
    simp [opposite, hδ]
  have h := B'.area_le hT' hinj hc (S.opposite_description hδ hs) hP hself he
  simpa only [opposite_patch, zero_add, neg_add_cancel] using h

#print axioms area_balance

end Slab
end KiwiLean.R403
