import KiwiLean.R403SpectralLifts
import KiwiLean.R403ClosedSections

/-!
# R403: equal areas from pre-exchange tangential covariance

We require the extra §4 commutations only for the original spectral cutoffs,
comparison and phase maps. Their bounded lifts, the global exchange, and
the two columns to which the trace is applied are all constructed below.
-/

open Filter MeasureTheory TopologicalSpace Set
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403

local notation "adj" => ContinuousLinearMap.adjoint

namespace Trace

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {u : F →L[ℂ] H} {Q : H →L[ℂ] H}

/-- Phase maps need not be isometries on their whole domain. -/
lemma norm_phase (hq : IsStarProjection Q) (hu : u ∘L adj u = Q) {v : F}
    (hv : ‖v‖ = 1) : ‖u v‖ ≤ 1 := by
  have h := ContinuousLinearMap.norm_adjoint_comp_self (adj u)
  rw [ContinuousLinearMap.adjoint_adjoint, hu, LinearIsometryEquiv.norm_map] at h
  have he := operator_norm_le_one hq
  refine (u.le_opNorm v).trans ?_
  rw [hv, mul_one]
  nlinarith [sq_nonneg (‖u‖ - 1)]

lemma phase_level (hq : IsStarProjection Q) (hu : u ∘L adj u = Q) (v : F) :
    Q (u v) = u v := by
  have he (y : H) (hy : Q y = 0) : adj u y = 0 := by
    have h := (adj u).apply_norm_sq_eq_inner_adjoint_right y
    rw [ContinuousLinearMap.adjoint_adjoint, hu, hy, inner_zero_right, map_zero] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  apply ext_inner_left ℂ
  intro x
  have hz : adj u (Q x) = adj u x := by
    rw [← sub_eq_zero, ← map_sub]
    apply he
    rw [map_sub, ← mul_apply_eq_comp, hq.isIdempotentElem.eq, sub_self]
  have hself : adj Q = Q := by rw [← ContinuousLinearMap.star_eq_adjoint, hq.isSelfAdjoint.star_eq]
  rw [← hself, ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left,
    hz, ContinuousLinearMap.adjoint_inner_left]

end Trace

namespace Slab

open Trace

variable {E L ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : Set E → H →L[ℂ] H} {M : E → H →L[ℂ] H}
    {S : Slab E L ι} {K : Set E} {γ : ℝ}

/-- The extra §4 input before any partial isometry is chosen. j is the
inclusion, u is the maximal-support phase map on the same initial space.
For the canonical lifts of the four original fields we require the
intertwining and commutations of twisted multipliers. -/
structure CovariantPlane (S : Slab E L ι) (K : Set E) (P : Set E → H →L[ℂ] H)
    (M : E → H →L[ℂ] H) (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] where
  j : F →L[ℂ] H
  u : F →L[ℂ] H
  v : F
  unit : ‖v‖ = 1
  isometry : ∀ x, ‖j x‖ = ‖x‖
  atom : P {0} (j v) = j v
  invariant : j ∘L adj j = P (S.level 0)
  phase : u ∘L adj u = P (S.level S.width)
  twists : ∀ (C A D N : EndSec L H) (J U : Sections L F →L[ℂ] Sections L H),
    Acts C (fun s ↦ P (cutoff K (S.base s))) →
    Acts A (fun s ↦ P (S.face s 0)) → Acts D (fun s ↦ P (S.face s S.width)) →
    Acts N (fun s ↦ M (S.base s)) →
    Acts J (fun _ ↦ j) → Acts U (fun _ ↦ u) → Nonempty (Twists C A D N J U v)

variable [Finite ι] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

namespace CovariantPlane

variable (B : CovariantPlane S K P M F)

lemma mass (hT : S.FullTangent) (hP : Spectral P)
    (hself : ∀ A, MeasurableSet A → IsSelfAdjoint (P A)) {δ : E}
    (hδ : S.height δ = S.width) :
    (∫⁻ s, ENNReal.ofReal (‖P (S.face s 0) (B.j B.v)‖ ^ 2) = volume (S.patchSet 0)) ∧
    (∫⁻ s, ENNReal.ofReal (‖P (S.face s S.width) (B.u B.v)‖ ^ 2) =
      volume (S.patchSet δ) * ENNReal.ofReal (‖B.u B.v‖ ^ 2)) := by
  have hz : P (S.level 0) (B.j B.v) = B.j B.v := by
    have h0 : {0} ⊆ S.level 0 := singleton_subset_iff.mpr (map_zero _)
    simpa only [B.atom, inter_eq_self_of_subset_right h0] using
      hP.inter (S.measurable_level 0) (measurableSet_singleton (0 : E)) (B.j B.v)
  have hl := S.measurable_level S.width
  have hq : IsStarProjection (P (S.level S.width)) := ⟨hP.idempotent hl, hself _ hl⟩
  constructor
  · simpa only [map_zero, hz, B.isometry, B.unit, one_pow, ENNReal.ofReal_one, mul_one]
      using S.spectral_plane_mass volume hT hP 0 (B.j B.v)
  · simpa only [hδ, phase_level hq B.phase B.v]
      using S.spectral_plane_mass volume hT hP δ (B.u B.v)

variable [SeparableSpace H]

/-- From the ambient a.e. comparison and the §4 input restricted to the
original fields, construct the global exchange and compare the areas. -/
theorem area_formula (ν : Measure E) [ν.IsAddHaarMeasure]
    (hT : S.FullTangent) (hinj : Function.Injective S.tangent)
    (hc : IsCompact K) (hs : S.ClosedDescription K) (hP : Spectral P)
    (hself : ∀ A, MeasurableSet A → IsSelfAdjoint (P A))
    (hM : Continuous M) (hproj : ∀ z, IsStarProjection (M z))
    (hγ : 0 ≤ γ) (hlt : γ < 1) (hcmp : ∀ᵐ z ∂ν, ‖P (cutoff K z) - M z‖ ≤ γ)
    {δ : E} (hδ : S.height δ = S.width) :
    volume (S.patchSet 0) = volume (S.patchSet δ) * ENNReal.ofReal (‖B.u B.v‖ ^ 2) := by
  have hpr {Z : Set E} (hz : MeasurableSet Z) : IsStarProjection (P Z) :=
    ⟨hP.idempotent hz, hself _ hz⟩
  have hm (b : ℝ) (x : H) : StronglyMeasurable (fun s ↦ P (S.face s b) x) :=
    hP.measurable_column hself (S.face_graph b) x
  have hp (b : ℝ) (s : L) : IsStarProjection (P (S.face s b)) :=
    hpr (S.measurable_face s b)
  have hp' (s : L) : IsStarProjection (P (cutoff K (S.base s))) := hpr (measurable_cutoff _ _)
  have hn (s : L) : IsStarProjection (M (S.base s)) := hproj _
  obtain ⟨A, hA⟩ := lift_projections (hp 0) (hm 0)
  obtain ⟨D, hD⟩ := lift_projections (hp S.width) (hm S.width)
  obtain ⟨C, hC⟩ := lift_projections hp' (hP.measurable_column hself (S.center_graph K))
  obtain ⟨N, hN⟩ := lift_projections hn (fun x ↦
    (show Continuous (fun s ↦ M (S.base s) x) by unfold base; fun_prop).stronglyMeasurable)
  obtain ⟨J, hJ⟩ := Acts.const L B.j
  obtain ⟨U, hU⟩ := Acts.const L B.u
  obtain ⟨tw⟩ := B.twists C A D N J U hC hA hD hN hJ hU
  have hk := S.describes_of_closed hs
  have hd (b : ℝ) (hb : b = 0 ∨ b = S.width) (s : L) :
      P (cutoff K (S.base s)) * P (S.face s b) = 0 :=
    hP.orthogonal (measurable_cutoff _ _) (S.measurable_face s b) (S.disjoint_face hk s hb)
  obtain ⟨V, hV⟩ := exchange_of_bounds hC hA hD hN hp' (hp 0) (hp S.width) hn
    (hd 0 (Or.inl rfl)) (hd S.width (Or.inr rfl)) hγ hlt
    (S.ae_face_bounds ν volume hk hP hM hγ hcmp)
  have hfix (b : ℝ) (s : L) (x : H) : P (S.level b) (P (S.face s b) x) = P (S.face s b) x := by
    have sub : S.face s b ⊆ S.level b := fun _ hθ ↦ hθ.1
    rw [hP.inter (S.measurable_level b) (S.measurable_face s b), inter_eq_self_of_subset_right sub]
  have hj (s : L) (x : H) : B.j (adj B.j (P (S.face s 0) x)) = P (S.face s 0) x := by
    rw [← ContinuousLinearMap.comp_apply, B.invariant, hfix]
  have hu (s : L) (x : H) :
      B.u (adj B.u (P (S.face s S.width) x)) = P (S.face s S.width) x := by
    rw [← ContinuousLinearMap.comp_apply, B.phase, hfix]
  obtain ⟨h₁, h₂⟩ := B.mass hT hP hself hδ
  have hf := S.patch_finite volume hinj hc hs (δ := 0)
    (by simp) (by simpa using S.pos.le)
  have hg := S.patch_finite volume hinj hc hs (δ := δ) (S.pos.le.trans hδ.ge) hδ.le
  rw [← h₁, ← h₂]
  exact global_trace hJ hU hA hD hj hu (hp 0) (hp S.width)
    hV.initial hV.final hV.localOp hV.localAdj (tw.inheritCovariance hV)
    (memLp_energy (hm 0 _).aestronglyMeasurable (h₁.trans_lt hf))
    (memLp_energy (hm S.width _).aestronglyMeasurable
      (h₂.trans_lt (ENNReal.mul_lt_top hg ENNReal.ofReal_lt_top)))

include B in
theorem area_le (ν : Measure E) [ν.IsAddHaarMeasure]
    (hT : S.FullTangent) (hinj : Function.Injective S.tangent)
    (hc : IsCompact K) (hs : S.ClosedDescription K) (hP : Spectral P)
    (hself : ∀ A, MeasurableSet A → IsSelfAdjoint (P A))
    (hM : Continuous M) (hproj : ∀ z, IsStarProjection (M z))
    (hγ : 0 ≤ γ) (hlt : γ < 1) (hcmp : ∀ᵐ z ∂ν, ‖P (cutoff K z) - M z‖ ≤ γ)
    {δ : E} (hδ : S.height δ = S.width) :
    volume (S.patchSet 0) ≤ volume (S.patchSet δ) := by
  have hm := S.measurable_level S.width
  have hq : IsStarProjection (P (S.level S.width)) := ⟨hP.idempotent hm, hself _ hm⟩
  have hu := norm_phase hq B.phase B.unit
  rw [B.area_formula ν hT hinj hc hs hP hself hM hproj hγ hlt hcmp hδ]
  apply mul_le_of_le_one_right bot_le
  exact ENNReal.ofReal_le_one.mpr (by nlinarith [norm_nonneg (B.u B.v)])

#print axioms area_formula
#print axioms area_le

end CovariantPlane
end Slab

universe w

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H]
    {F : (E →L[ℝ] ℝ) → Type*} [∀ f, NormedAddCommGroup (F f)]
    [∀ f, InnerProductSpace ℂ (F f)] [∀ f, CompleteSpace (F f)]
    {P : Set E → H →L[ℂ] H} {M : E → H →L[ℂ] H} {γ : ℝ}

/-- The stationary bound and the *pre-exchange* §4 data imply equality of
all supporting sections. No lift, polar factor, trace, area estimate or
facet list is supplied as a hypothesis. -/
theorem balanced_sections_of_covariance
    (ν : Measure E) [ν.IsAddHaarMeasure]
    (hK : Convex ℝ K) (hc : IsCompact K) (ho : (interior K).Nonempty)
    (hP : Spectral P) (hself : ∀ A, MeasurableSet A → IsSelfAdjoint (P A))
    (hatom : ∃ v, v ≠ 0 ∧ P {0} v = v)
    (hM : Continuous M) (hproj : ∀ z, IsStarProjection (M z))
    (hγ : 0 ≤ γ) (hlt : γ < 1)
    (hcmp : ∀ᵐ z ∂ν, ‖P (cutoff K z) - M z‖ ≤ γ)
    (hsys : ∀ (f : E →L[ℝ] ℝ), f ≠ 0 → ∀ {ι : Type w} [Finite ι] (S : Slab E f.ker ι),
      S.ClosedDescription K → S.tangent = f.ker.subtypeL → (S.height = f ∨ S.height = -f) →
      Nonempty (S.CovariantPlane K P M (F f))) :
    ∀ (f : E →L[ℝ] ℝ), f ≠ 0 → ∀ p ∈ K, ∀ q ∈ K, (∀ x ∈ K, f p ≤ f x) →
      (∀ x ∈ K, f x ≤ f q) → ∀ (μ : Measure f.ker), ∀ [μ.IsAddHaarMeasure],
      μ {v : f.ker | p + v ∈ K} = μ {v : f.ker | q + v ∈ K} := by
  obtain ⟨V, hV, hull⟩ := polytope_of_stationary ν hK hc ho hP hatom hM
    (fun z x ↦ by rw [← mul_apply_eq_comp, (hproj z).isIdempotentElem.eq]) hγ hlt hcmp
  refine balanced_sections_of_patches hV hull hK ho ?_
  intro f hf ι hi S hs ht hh δ hδ
  obtain ⟨B⟩ := hsys f hf S hs ht (Or.inl hh)
  obtain ⟨B'⟩ := hsys f hf (S.opposite δ) (S.opposite_description hδ hs) ht
    (Or.inr (congrArg Neg.neg hh))
  have hinj : Function.Injective S.tangent := by rw [ht]; exact Subtype.val_injective
  have hT : S.FullTangent := by
    intro d hd
    rw [hh] at hd
    exact ⟨⟨d, hd⟩, by rw [ht]; rfl⟩
  have hT' : (S.opposite δ).FullTangent := by
    intro x hx
    exact hT x (by simpa [Slab.opposite] using hx)
  have he : (S.opposite δ).height (-δ) = (S.opposite δ).width := by
    simp [Slab.opposite, hδ]
  apply le_antisymm (B.area_le ν hT hinj hc hs hP hself hM hproj hγ hlt hcmp hδ)
  have h := B'.area_le ν hT' hinj hc (S.opposite_description hδ hs)
    hP hself hM hproj hγ hlt hcmp he
  simpa only [Slab.opposite_patch, zero_add, neg_add_cancel] using h

#print axioms balanced_sections_of_covariance

end KiwiLean.R403
