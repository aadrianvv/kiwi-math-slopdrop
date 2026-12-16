import KiwiLean.R403SupportingPlanes

/-!
# R403 §6: spectral mass of translated parallel faces

An exact Fubini identity for every scalar spectral measure, with no density
assumption on it and no finite multiplicity hypothesis on normal eigenspaces.
We then compare the two operator energies without presupposing a trace identity.
-/

open Filter Set MeasureTheory Topology
open scoped ENNReal InnerProductSpace
noncomputable section
namespace KiwiLean.R403

variable {E L ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L]

namespace Slab

variable (S : Slab E L ι)

/-- Tangential parameters of the open section through `p + δ`. -/
def patchSet (δ : E) : Set L := {s | S.clear (S.tangent s + δ)}

/-- Spectral hyperplane for a specified normal frequency. -/
def level (b : ℝ) : Set E := {θ | S.height θ = b}

/-- Completeness of the tangential coordinate system. -/
def FullTangent : Prop := ∀ d, S.height d = 0 → ∃ t, S.tangent t = d

variable [MeasurableSpace L] [BorelSpace L]

lemma patch_measure (ν : Measure L) [ν.IsAddHaarMeasure] (hT : S.FullTangent)
    {δ θ : E} (h : S.height θ = S.height δ) :
    ν (S.patchSet θ) = ν (S.patchSet δ) := by
  obtain ⟨t, ht⟩ := hT (θ - δ) (by rw [map_sub, h, sub_self])
  have heq : S.patchSet θ = (fun s ↦ s + t) ⁻¹' S.patchSet δ := by
    ext s
    change S.clear (S.tangent s + θ) ↔ S.clear (S.tangent (s + t) + δ)
    rw [map_add, ht, add_assoc, sub_add_cancel]
  rw [heq, measure_preimage_add_right]

lemma measure_fiber (ν : Measure L) [ν.IsAddHaarMeasure] (hT : S.FullTangent)
    (δ θ : E) :
    ν {s | θ ∈ S.face s (S.height δ)} =
      (S.level (S.height δ)).indicator (fun _ ↦ ν (S.patchSet δ)) θ := by
  by_cases h : θ ∈ S.level (S.height δ)
  · rw [indicator_of_mem h]
    have heq : {s | θ ∈ S.face s (S.height δ)} = S.patchSet θ :=
      Set.ext fun _ ↦ and_iff_right h
    rw [heq, S.patch_measure ν hT (show S.height θ = S.height δ from h)]
  · rw [indicator_of_notMem h]
    have heq : {s | θ ∈ S.face s (S.height δ)} = ∅ :=
      eq_empty_of_forall_notMem fun _ hs ↦ h hs.1
    rw [heq, measure_empty]

variable [FiniteDimensional ℝ L]

omit [BorelSpace L] in
/-- Compactness bounds the area on which (5) will first be applied. -/
lemma patch_finite (ν : Measure L) [ν.IsAddHaarMeasure]
    (hinj : Function.Injective S.tangent) {K : Set E} (hc : IsCompact K)
    (hs : S.ClosedDescription K) {δ : E} (hl : 0 ≤ S.height δ) (hu : S.height δ ≤ S.width) :
    ν (S.patchSet δ) < ∞ := by
  have he : IsClosedEmbedding S.tangent :=
    LinearMap.isClosedEmbedding_of_injective (f := S.tangent.toLinearMap)
      (LinearMap.ker_eq_bot.mpr hinj)
  have he' : IsClosedEmbedding (fun s ↦ S.p + (S.tangent s + δ)) :=
    (Homeomorph.addLeft S.p).isClosedEmbedding.comp
      ((Homeomorph.addRight δ).isClosedEmbedding.comp he)
  refine lt_of_le_of_lt (measure_mono ?_) ((he'.isCompact_preimage hc).measure_lt_top (μ := ν))
  intro s h
  change S.p + (S.tangent s + δ) ∈ K
  rw [hs, map_add, S.parallel, zero_add]
  exact ⟨hl, hu, fun i ↦ (h i).le⟩

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Finite ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace L] [FiniteDimensional ℝ L] [BorelSpace L] [Finite ι] in
lemma measurable_level (b : ℝ) : MeasurableSet (S.level b) :=
  (isClosed_eq S.height.continuous continuous_const).measurableSet

/-- Fubini on the *whole* tangent plane. The normal slice is taken with
respect to σ, which need not be absolutely continuous. -/
theorem plane_mass (ν : Measure L) [ν.IsAddHaarMeasure] (hT : S.FullTangent)
    (σ : Measure E) [IsFiniteMeasure σ] (δ : E) :
    ∫⁻ s, σ (S.face s (S.height δ)) ∂ν =
      ν (S.patchSet δ) * σ (S.level (S.height δ)) := by
  let B : Set (L × E) := {w | w.2 ∈ S.face w.1 (S.height δ)}
  have hm : MeasurableSet B := by
    have hc : MeasurableSet {w : L × E | S.clear (S.tangent w.1 + w.2)} := by
      unfold clear
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦
        (isOpen_lt (show Continuous (fun w : L × E ↦ S.wall i (S.tangent w.1 + w.2))
          by fun_prop) continuous_const).measurableSet
    exact (isClosed_eq (S.height.continuous.comp continuous_snd) continuous_const).measurableSet.inter hc
  calc
    _ = (ν.prod σ) B := (Measure.prod_apply hm).symm
    _ = ∫⁻ θ, ν {s | θ ∈ S.face s (S.height δ)} ∂σ := Measure.prod_apply_symm hm
    _ = ∫⁻ θ, (S.level (S.height δ)).indicator (fun _ ↦ ν (S.patchSet δ)) θ ∂σ := by
      simp_rw [S.measure_fiber ν hT δ]
    _ = _ := lintegral_indicator_const (S.measurable_level _) _

/-- Exact spectral formula even for vectors not supported on the level. -/
theorem spectral_plane_mass (ν : Measure L) [ν.IsAddHaarMeasure] (hT : S.FullTangent)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {P : Set E → H →L[ℂ] H} (hP : Spectral P) (δ : E) (x : H) :
    ∫⁻ s, ENNReal.ofReal (‖P (S.face s (S.height δ)) x‖ ^ 2) ∂ν =
      ν (S.patchSet δ) * ENNReal.ofReal (‖P (S.level (S.height δ)) x‖ ^ 2) := by
  obtain ⟨σ, hfin, hs⟩ := hP.scalar x
  have heq (B : Set E) (hm : MeasurableSet B) : ENNReal.ofReal (‖P B x‖ ^ 2) = σ B := by
    rw [← hs B hm, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [heq _ (S.measurable_level _), ← S.plane_mass ν hT σ δ]
  exact lintegral_congr_ae (Eventually.of_forall fun s ↦ heq _ (S.measurable_face s _))

#print axioms plane_mass
#print axioms spectral_plane_mass

end Slab

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma energy_of_initial {V A : H →L[ℂ] H} (hA : IsStarProjection A) (hv : star V * V = A)
    (x : H) : ‖V x‖ ^ 2 = ‖A x‖ ^ 2 := by
  have h (T : H →L[ℂ] H) : ‖T x‖ ^ 2 = RCLike.re ⟪x, (star T * T) x⟫_ℂ := by
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
  rw [h V, h A, hv, hA.isSelfAdjoint.star_eq, hA.isIdempotentElem.eq]

lemma fixed_by_final {V A D : H →L[ℂ] H} (hA : IsStarProjection A)
    (h₁ : star V * V = A) (h₂ : V * star V = D) : D * V = V := by
  rw [← h₂, mul_assoc, h₁]
  apply sub_eq_zero.mp
  apply star_mul_self_eq_zero.mp
  rw [star_sub, star_mul, hA.isSelfAdjoint.star_eq, sub_mul, mul_sub, mul_sub,
    mul_assoc A, ← mul_assoc (star V) V A, h₁, hA.isIdempotentElem.eq, sub_self,
    mul_assoc A, h₁, sub_self, sub_zero]

/-- If U is multiplication by a maximal-support normal phase and
U U* fixes the final projection, then W = U* V has the stated energies. -/
theorem transferred_energies {U V A D : H →L[ℂ] H}
    (hA : IsStarProjection A) (hD : IsStarProjection D)
    (h₁ : star V * V = A) (h₂ : V * star V = D) (hU : U * star U * D = D) (x : H) :
    ‖(star U * V) x‖ ^ 2 = ‖A x‖ ^ 2 ∧
    ‖star (star U * V) x‖ ^ 2 = ‖D (U x)‖ ^ 2 := by
  constructor
  · apply energy_of_initial hA
    have hV := fixed_by_final hA h₁ h₂
    have hfix : U * star U * V = V := by
      calc
        _ = U * star U * (D * V) := by rw [hV]
        _ = _ := by rw [← mul_assoc, hU, hV]
    rw [star_mul, star_star, mul_assoc, ← mul_assoc U, hfix, h₁]
  · rw [star_mul, star_star, mul_apply_eq_comp]
    exact energy_of_initial hD (by rw [star_star, h₂]) _

#print axioms transferred_energies

end Operators

namespace Slab

variable [Finite ι] [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : Set E → H →L[ℂ] H} (S : Slab E L ι)

/-- The two sides of the putative trace (5), evaluated *separately*.
The input U is the normal phase map, extended by zero off the invariant
space; its final projection is the spectral level at the width. The field V
implements the two face projections. No trace identity is used. -/
theorem energies_as_areas (ν : Measure L) [ν.IsAddHaarMeasure] (hT : S.FullTangent)
    (hP : Spectral P) (hself : ∀ B, MeasurableSet B → IsSelfAdjoint (P B))
    {v : H} (hv : ‖v‖ = 1) (hatom : P {0} v = v)
    {δ : E} (hδ : S.height δ = S.width)
    {U : H →L[ℂ] H} (hU : U * star U = P (S.level S.width))
    {V : L → H →L[ℂ] H}
    (hV : ∀ᵐ s ∂ν, star (V s) * V s = P (S.face s 0) ∧
      V s * star (V s) = P (S.face s S.width)) :
    (∫⁻ s, ENNReal.ofReal (‖(star U * V s) v‖ ^ 2) ∂ν = ν (S.patchSet 0)) ∧
    (∫⁻ s, ENNReal.ofReal (‖star (star U * V s) v‖ ^ 2) ∂ν =
      ν (S.patchSet δ) * ENNReal.ofReal (‖U v‖ ^ 2)) := by
  have hp {B : Set E} (hm : MeasurableSet B) : IsStarProjection (P B) :=
    ⟨hP.idempotent hm, hself B hm⟩
  have hL := S.measurable_level S.width
  have hfixed : P (S.level S.width) * U = U := by
    have hu := fixed_by_final (V := star U) (D := star U * U) (hp hL)
      (by rw [star_star, hU]) (by rw [star_star])
    have h := congrArg star hu
    simp only [star_mul, star_star] at h
    rw [← hU, mul_assoc]
    exact h
  have hz : P (S.level 0) v = v := by
    have h0 : {0} ⊆ S.level 0 := singleton_subset_iff.mpr (map_zero _)
    simpa only [hatom, inter_eq_self_of_subset_right h0] using
      hP.inter (S.measurable_level 0) (measurableSet_singleton (0 : E)) v
  have henergy : ∀ᵐ s ∂ν,
      ‖(star U * V s) v‖ ^ 2 = ‖P (S.face s 0) v‖ ^ 2 ∧
      ‖star (star U * V s) v‖ ^ 2 = ‖P (S.face s S.width) (U v)‖ ^ 2 := by
    filter_upwards [hV] with s h
    have ha := S.measurable_face s 0
    have hd := S.measurable_face s S.width
    apply transferred_energies (hp ha) (hp hd) h.1 h.2
    have hsub : S.face s S.width ⊆ S.level S.width := fun _ hθ ↦ hθ.1
    rw [hU]
    apply ContinuousLinearMap.ext
    intro x
    rw [mul_apply_eq_comp, hP.inter hL hd, inter_eq_self_of_subset_right hsub]
  constructor
  · have h := S.spectral_plane_mass ν hT hP 0 v
    simp only [map_zero, hz, hv, one_pow, ENNReal.ofReal_one, mul_one] at h
    rw [← h]
    exact lintegral_congr_ae (henergy.mono fun _ he ↦ congrArg ENNReal.ofReal he.1)
  · have h := S.spectral_plane_mass ν hT hP δ (U v)
    rw [hδ, ← mul_apply_eq_comp, hfixed] at h
    rw [← h]
    exact lintegral_congr_ae (henergy.mono fun _ he ↦ congrArg ENNReal.ofReal he.2)

#print axioms energies_as_areas

end Slab
end KiwiLean.R403
