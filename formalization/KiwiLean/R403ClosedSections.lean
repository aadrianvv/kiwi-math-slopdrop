import KiwiLean.R403AreaBalance

/-!
# R403: equal measures of the closed supporting sections

This is the input to the geometric uniqueness step. The contribution of
transverse walls is Haar-null even when the exposed face is not a facet.
-/

open Filter MeasureTheory Set Topology
noncomputable section
namespace KiwiLean.R403

universe u

namespace Slab

variable {E L ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [Finite ι] (S : Slab E L ι)

lemma isOpen_patch (δ : E) : IsOpen (S.patchSet δ) := by
  unfold patchSet clear
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt (show Continuous (fun s ↦ S.wall i (S.tangent s + δ)) by fun_prop)
      continuous_const

variable [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]

/-- Passing between a section of the closed body and the strict patch is
legitimate for every Haar normalization on the tangent space. -/
theorem closed_section_mass {K : Set E} (hs : S.ClosedDescription K) {δ : E}
    (hl : 0 ≤ S.height δ) (hu : S.height δ ≤ S.width)
    (μ : Measure L) [μ.IsAddHaarMeasure] :
    μ {s | S.p + δ + S.tangent s ∈ K} = μ (S.patchSet δ) := by
  apply measure_congr
  have hn : ∀ᵐ s ∂μ, δ ∉ S.bad s := by simpa [ae_iff] using S.transverse_null μ δ
  filter_upwards [hn] with s hbad
  apply propext
  change S.p + δ + S.tangent s ∈ K ↔ S.clear (S.tangent s + δ)
  rw [add_assoc, add_comm δ, hs, map_add, S.parallel, zero_add]
  exact ⟨fun h i ↦ lt_of_le_of_ne (h.2.2 i) (fun he ↦ hbad ⟨i, he⟩),
    fun h ↦ ⟨hl, hu, fun i ↦ (h i).le⟩⟩

end Slab

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {V K : Set E}

/-- Assemble equality for *all* support sections from equality for the
strict patches, using the finite hull only to construct the slab. -/
theorem balanced_sections_of_patches (hV : V.Finite) (hull : convexHull ℝ V = K)
    (hK : Convex ℝ K) (ho : (interior K).Nonempty)
    (hareas : ∀ (f : E →L[ℝ] ℝ), f ≠ 0 → ∀ {ι : Type u} [Finite ι] (S : Slab E f.ker ι),
      S.ClosedDescription K → S.tangent = f.ker.subtypeL → S.height = f →
      ∀ δ, S.height δ = S.width → volume (S.patchSet 0) = volume (S.patchSet δ)) :
    ∀ (f : E →L[ℝ] ℝ), f ≠ 0 → ∀ p ∈ K, ∀ q ∈ K, (∀ x ∈ K, f p ≤ f x) →
      (∀ x ∈ K, f x ≤ f q) → ∀ (μ : Measure f.ker), ∀ [μ.IsAddHaarMeasure],
      μ {v : f.ker | p + v ∈ K} = μ {v : f.ker | q + v ∈ K} := by
  intro f hf p hp q hq hl hu μ hμ
  obtain ⟨ι, hi, S, hs, hbase, ht, hh, hδ⟩ :=
    exists_support_slab hV hull hK ho hf hp hq hl hu
  have hm := hareas f hf S hs ht hh (q - p) hδ
  have ha := S.closed_section_mass hs (δ := 0) (by simp) (by simpa using S.pos.le) μ
  have hb := S.closed_section_mass hs (δ := q - p) (S.pos.le.trans hδ.ge) hδ.le μ
  rw [hbase, ht, add_zero] at ha
  rw [hbase, ht, add_sub_cancel] at hb
  refine ha.trans (Eq.trans ?_ hb.symm)
  rw [Measure.measure_isAddHaarMeasure_eq_smul_of_isOpen μ volume (S.isOpen_patch 0),
    Measure.measure_isAddHaarMeasure_eq_smul_of_isOpen μ volume (S.isOpen_patch (q - p)), hm]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : (E →L[ℝ] ℝ) → Type*} [∀ f, NormedAddCommGroup (F f)]
    [∀ f, InnerProductSpace ℂ (F f)] [∀ f, CompleteSpace (F f)]
    {P : Set E → H →L[ℂ] H} {M : E → H →L[ℂ] H} {γ : ℝ}

/-- The stationary bound and the extra oriented §4 data imply equality of
the supporting sections for each nonzero direction, for any choice of
origins on either support and any single Haar normalization on the kernel. -/
theorem balanced_sections_of_plane_systems
    (ν : Measure E) [ν.IsAddHaarMeasure]
    (hK : Convex ℝ K) (hc : IsCompact K) (ho : (interior K).Nonempty)
    (hP : Spectral P) (hself : ∀ A, MeasurableSet A → IsSelfAdjoint (P A))
    (hatom : ∃ v, v ≠ 0 ∧ P {0} v = v)
    (hM : Continuous M) (hid : ∀ z x, M z (M z x) = M z x)
    (hγ : 0 ≤ γ) (hlt : γ < 1)
    (hcmp : ∀ᵐ z ∂ν, ‖P (cutoff K z) - M z‖ ≤ γ)
    (hsys : ∀ (f : E →L[ℝ] ℝ), f ≠ 0 → ∀ {ι : Type u} [Finite ι] (S : Slab E f.ker ι),
      S.ClosedDescription K → S.tangent = f.ker.subtypeL → (S.height = f ∨ S.height = -f) →
      Nonempty (S.PlaneSystem P (F f))) :
    ∀ (f : E →L[ℝ] ℝ), f ≠ 0 → ∀ p ∈ K, ∀ q ∈ K, (∀ x ∈ K, f p ≤ f x) →
      (∀ x ∈ K, f x ≤ f q) → ∀ (μ : Measure f.ker), ∀ [μ.IsAddHaarMeasure],
      μ {v : f.ker | p + v ∈ K} = μ {v : f.ker | q + v ∈ K} := by
  obtain ⟨V, hV, hull⟩ := polytope_of_stationary ν hK hc ho hP hatom hM hid hγ hlt hcmp
  refine balanced_sections_of_patches hV hull hK ho ?_
  intro f hf ι hi S hs ht hh δ hδ
  obtain ⟨B⟩ := hsys f hf S hs ht (Or.inl hh)
  obtain ⟨B'⟩ := hsys f hf (S.opposite δ) (S.opposite_description hδ hs) ht
    (Or.inr (congrArg Neg.neg hh))
  refine Slab.area_balance hδ B B' ?_ ?_ hc hs hP hself
  · intro d hd
    rw [hh] at hd
    exact ⟨⟨d, hd⟩, by rw [ht]; rfl⟩
  · rw [ht]
    exact Subtype.val_injective

#print axioms Slab.closed_section_mass
#print axioms balanced_sections_of_plane_systems

end KiwiLean.R403
