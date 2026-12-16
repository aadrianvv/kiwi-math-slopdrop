import KiwiLean.R403Stationary
import Mathlib.MeasureTheory.Measure.Prod

/-!
# R403 §3: one-sided facet limits over an entire supporting plane

The input geometry here is an explicit open slab cut by finitely many
transverse halfspaces. The upper face is allowed to be empty. We derive
the two bounds (3) from the a.e. ambient estimate (2). In place of a single
spectral control measure, we use the scalar measures on a dense sequence.
-/

open Filter Set MeasureTheory Topology TopologicalSpace
noncomputable section
namespace KiwiLean.R403

variable {E L ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- Coordinates relative to the chosen lower supporting plane. For the
manuscript, `tangent` is inclusion of the tangent space, and `height` is the
inward unit normal functional. Only transversality, not normalization, is used. -/
structure Slab (E L ι : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L] where
  p : E
  tangent : L →L[ℝ] E
  height : E →L[ℝ] ℝ
  parallel : ∀ s, height (tangent s) = 0
  inward : ∃ v, 0 < height v
  width : ℝ
  pos : 0 < width
  wall : ι → E →L[ℝ] ℝ
  cap : ι → ℝ
  transverse : ∀ i, ∃ d, wall i (tangent d) ≠ 0

namespace Slab

variable (W : Slab E L ι) {K : Set E}

/-- Parameter on the lower supporting plane. -/
def base (s : L) : E := W.p + W.tangent s

/-- All other supporting inequalities are strict. -/
def clear (x : E) : Prop := ∀ i, W.wall i x < W.cap i

/-- An explicit open halfspace description of the interior is required. -/
def Describes (K : Set E) : Prop :=
  ∀ x, W.p + x ∈ interior K ↔ 0 < W.height x ∧ W.height x < W.width ∧ W.clear x

/-- The selected parallel face as a set of frequencies, including only
points where the transverse inequalities are strict. -/
def face (s : L) (b : ℝ) : Set E := {θ | W.height θ = b ∧ W.clear (W.tangent s + θ)}

/-- The only possible ambiguities are on the transverse hyperplanes. -/
def bad (s : L) : Set E := {θ | ∃ i, W.wall i (W.tangent s + θ) = W.cap i}

lemma mem_center (hK : W.Describes K) (s : L) (θ : E) :
    θ ∈ cutoff K (W.base s) ↔
      0 < W.height θ ∧ W.height θ < W.width ∧ W.clear (W.tangent s + θ) := by
  change W.p + W.tangent s + θ ∈ interior K ↔ _
  rw [add_assoc, hK, map_add, W.parallel, zero_add]

lemma mem_shift (hK : W.Describes K) (s : L) (θ n : E) (t : ℝ) :
    θ ∈ cutoff K (W.base s + t • n) ↔
      0 < W.height θ + t * W.height n ∧ W.height θ + t * W.height n < W.width ∧
        W.clear (W.tangent s + θ + t • n) := by
  change W.p + W.tangent s + t • n + θ ∈ interior K ↔ _
  rw [add_right_comm, add_assoc W.p, add_assoc W.p, hK,
    map_add, map_add, W.parallel, zero_add, map_smul, smul_eq_mul]

lemma disjoint_face (hK : W.Describes K) (s : L) {b : ℝ} (hb : b = 0 ∨ b = W.width) :
    Disjoint (cutoff K (W.base s)) (W.face s b) := by
  refine disjoint_left.mpr fun θ hθ hface ↦ ?_
  obtain ⟨hl, hu, -⟩ := (W.mem_center hK s θ).mp hθ
  rcases hb with rfl | rfl
  · exact hl.ne' hface.1
  · exact hu.ne hface.1

variable [Finite ι]

lemma clear_stable {s : L} {θ : E} (hθ : θ ∉ W.bad s) (n : E) :
    ∀ᶠ t in 𝓝 (0 : ℝ), W.clear (W.tangent s + θ + t • n) ↔ W.clear (W.tangent s + θ) := by
  suffices ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, W.wall i (W.tangent s + θ + t • n) < W.cap i ↔
      W.wall i (W.tangent s + θ) < W.cap i from this.mono fun _ ht ↦ forall_congr' ht
  rw [eventually_all]
  intro i
  have hc : ContinuousAt (fun t : ℝ ↦ W.wall i (W.tangent s + θ + t • n)) 0 := by fun_prop
  rcases lt_or_gt_of_ne (show W.wall i (W.tangent s + θ) ≠ W.cap i from fun h ↦ hθ ⟨i, h⟩)
    with hlt | hgt
  · exact (hc.eventually_lt (continuousAt_const (y := W.cap i))
      (by simpa using hlt)).mono fun _ ht ↦ iff_of_true ht hlt
  · exact ((continuousAt_const (y := W.cap i)).eventually_lt hc
      (by simpa using hgt)).mono fun _ ht ↦ iff_of_false ht.not_gt hgt.not_gt

private lemma sign_stable (a b : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a + t * b ↔ 0 < a ∨ (a = 0 ∧ 0 < b) := by
  have hc : ContinuousAt (fun t : ℝ ↦ a + t * b) 0 := by fun_prop
  rcases lt_trichotomy 0 a with ha | ha | ha
  · exact (((continuousAt_const (y := (0 : ℝ))).eventually_lt hc (by simpa using ha)).filter_mono
      nhdsWithin_le_nhds).mono fun _ ht ↦ iff_of_true ht (Or.inl ha)
  · subst a
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    simpa using (mul_pos_iff_of_pos_left (show 0 < t from ht) (b := b))
  · exact ((hc.eventually_lt (continuousAt_const (y := (0 : ℝ))) (by simpa using ha)).filter_mono
      nhdsWithin_le_nhds).mono fun _ ht ↦ iff_of_false ht.not_gt (by simp [ha.not_gt, ha.ne])

private lemma interval_trace (x y b w : ℝ) (hw : 0 < w)
    (hy : (0 < y ∧ b = 0) ∨ (y < 0 ∧ b = w)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 < x + t * y ∧ x + t * y < w) ↔ (0 < x ∧ x < w) ∨ x = b := by
  filter_upwards [sign_stable x y, sign_stable (w - x) (-y)] with t h₁ h₂
  rw [mul_neg, ← sub_eq_add_neg, ← sub_add_eq_sub_sub, sub_pos] at h₂
  rw [h₁, h₂]
  rcases hy with ⟨hp, rfl⟩ | ⟨hn, rfl⟩
  · simp only [hp, and_true, neg_pos, hp.not_gt, and_false, or_false, sub_pos]
    grind
  · simp only [hn.not_gt, and_false, or_false, neg_pos, hn, and_true, sub_pos, sub_eq_zero]
    grind

/-- Off the bad set the inner and outer cutoffs agree eventually with the
center plus the appropriate open face. On the bad set remove both sides. -/
theorem face_stable (hK : W.Describes K) (s : L) {n : E} {b : ℝ}
    (hn : (0 < W.height n ∧ b = 0) ∨ (W.height n < 0 ∧ b = W.width)) (θ : E) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      θ ∈ cutoff K (W.base s + t • n) \ W.bad s ↔ θ ∈ cutoff K (W.base s) ∪ W.face s b := by
  by_cases hbad : θ ∈ W.bad s
  · have hnot : ¬W.clear (W.tangent s + θ) := by
      obtain ⟨i, hi⟩ := hbad
      exact fun h ↦ (h i).ne hi
    exact Eventually.of_forall fun _ ↦ by
      simp only [Set.mem_sdiff, hbad, not_true_eq_false, and_false, mem_union, W.mem_center hK,
        face, mem_ofPred_eq, hnot, or_false]
  · filter_upwards [interval_trace (W.height θ) (W.height n) b W.width W.pos hn,
      (W.clear_stable hbad n).filter_mono nhdsWithin_le_nhds] with t hi hclear
    rw [Set.mem_sdiff, W.mem_shift hK, and_iff_left hbad, hclear, ← and_assoc, hi,
      or_and_right, mem_union, W.mem_center hK, and_assoc]
    rfl

#print axioms face_stable

variable [MeasurableSpace E] [BorelSpace E]

lemma measurable_bad (s : L) : MeasurableSet (W.bad s) := by
  unfold bad
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i ↦
    (isClosed_eq (show Continuous (fun θ ↦ W.wall i (W.tangent s + θ)) by fun_prop)
      continuous_const).measurableSet

lemma measurable_face (s : L) (b : ℝ) : MeasurableSet (W.face s b) := by
  have hc : MeasurableSet {θ | W.clear (W.tangent s + θ)} := by
    unfold clear
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦
      (isOpen_lt (show Continuous (fun θ ↦ W.wall i (W.tangent s + θ)) by fun_prop)
        continuous_const).measurableSet
  exact (isClosed_eq W.height.continuous continuous_const).measurableSet.inter hc

variable [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]

/-- Every level of a nonzero continuous linear functional is Haar-null. -/
private lemma level_null (ν : Measure L) [ν.IsAddHaarMeasure] (f : L →L[ℝ] ℝ)
    (hf : ∃ d, f d ≠ 0) (c : ℝ) : ν {s | f s = c} = 0 := by
  obtain ⟨d, hd⟩ := hf
  let T := LinearMap.ker f.toLinearMap
  have hT : T ≠ ⊤ := by
    intro h
    exact hd (show d ∈ T by rw [h]; exact Submodule.mem_top)
  have heq : {s | f s = c} = (fun s ↦ s + (-c / f d) • d) ⁻¹' (T : Set L) := by
    ext s
    change f s = c ↔ f (s + (-c / f d) • d) = 0
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hd, ← sub_eq_add_neg, sub_eq_zero]
  rw [heq, measure_preimage_add_right, Measure.addHaar_submodule _ _ hT]

omit [BorelSpace E] [MeasurableSpace E] in
lemma transverse_null (ν : Measure L) [ν.IsAddHaarMeasure] (θ : E) :
    ν {s | θ ∈ W.bad s} = 0 := by
  change ν {s | ∃ i, W.wall i (W.tangent s + θ) = W.cap i} = 0
  rw [Set.ofPred_exists]
  apply measure_iUnion_null
  intro i
  simp only [map_add, ← eq_sub_iff_add_eq]
  exact level_null ν ((W.wall i).comp W.tangent) (W.transverse i) (W.cap i - W.wall i θ)

variable [FiniteDimensional ℝ E]

/-- Fubini, first with a fixed scalar control measure. -/
private lemma ae_scalar_bad (ν : Measure L) [ν.IsAddHaarMeasure] (σ : Measure E)
    [IsFiniteMeasure σ] : ∀ᵐ s ∂ν, σ (W.bad s) = 0 := by
  have meas : MeasurableSet {z : L × E | z.2 ∈ W.bad z.1} := by
    change MeasurableSet {z : L × E | ∃ i, W.wall i (W.tangent z.1 + z.2) = W.cap i}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i ↦
      (isClosed_eq (show Continuous (fun z : L × E ↦ W.wall i (W.tangent z.1 + z.2))
        by fun_prop) continuous_const).measurableSet
  have h : ∀ᵐ s ∂ν, ∀ᵐ θ ∂σ, θ ∉ W.bad s := by
    apply (Measure.ae_ae_comm (p := fun s θ ↦ θ ∉ W.bad s) meas.compl).mpr
    exact Eventually.of_forall fun θ ↦ by simpa [ae_iff] using W.transverse_null ν θ
  simpa [ae_iff] using h

/-- Almost every parameter on the whole plane avoids all bad frequencies
up to a null spectral projection. The exceptional set is not allowed to
depend on the vector to which one applies the projection. -/
theorem ae_spectral_bad (ν : Measure L) [ν.IsAddHaarMeasure]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [SeparableSpace H]
    {P : Set E → H →L[ℂ] H} (hP : Spectral P) : ∀ᵐ s ∂ν, P (W.bad s) = 0 := by
  have h : ∀ᵐ s ∂ν, ∀ i, P (W.bad s) (denseSeq H i) = 0 := by
    refine ae_all_iff.mpr fun i ↦ ?_
    obtain ⟨σ, hfin, hs⟩ := hP.scalar (denseSeq H i)
    filter_upwards [W.ae_scalar_bad ν σ] with s hzero
    have heq := hs _ (W.measurable_bad s)
    rw [hzero, ENNReal.toReal_zero] at heq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp heq.symm)
  filter_upwards [h] with s hs
  have heq : ⇑(P (W.bad s)) = fun _ ↦ (0 : H) :=
    (denseRange_denseSeq H).equalizer (P _).continuous continuous_const (funext hs)
  exact ContinuousLinearMap.ext fun x ↦ congrFun heq x

#print axioms ae_spectral_bad

end Slab

section Spectral

variable {F H : Type*} [MeasurableSpace F] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {P : Set F → H →L[ℂ] H}

lemma Spectral.empty (hP : Spectral P) : P ∅ = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨σ, -, hs⟩ := hP.scalar x
  have heq := hs ∅ .empty
  rw [measure_empty, ENNReal.toReal_zero] at heq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp heq.symm)

lemma Spectral.diff_null (hP : Spectral P) {S T : Set F}
    (hs : MeasurableSet S) (ht : MeasurableSet T) (hz : P T = 0) : P (S \ T) = P S := by
  apply ContinuousLinearMap.ext
  intro x
  rw [hP.split hs ht, ← hP.inter hs ht, hz, zero_apply, map_zero, add_zero]

end Spectral

section Comparison

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {K : Set E} {P : Set E → H →L[ℂ] H} {M : E → H →L[ℂ] H} {γ : ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma measurable_cutoff (K : Set E) (z : E) : MeasurableSet (cutoff K z) :=
  (isOpen_interior.preimage (show Continuous (fun θ ↦ z + θ) by fun_prop)).measurableSet

/-- At each fixed base point, choose a direction in a prescribed open halfspace
so that all sampled points on the ray are good. The direction may depend on
the base point, and need not be exactly perpendicular to the plane. -/
private lemma good_ray (μ : Measure E) [μ.IsAddHaarMeasure] {U : Set E}
    (hU : IsOpen U) (hne : U.Nonempty) (z : E) {u : ℕ → ℝ} (hu : ∀ i, 0 < u i)
    {G : E → Prop} (hg : ∀ᵐ w ∂μ, G w) : ∃ n ∈ U, ∀ i, G (z + u i • n) := by
  have h : ∀ᵐ n ∂μ, ∀ i, G (z + u i • n) := by
    refine ae_all_iff.mpr fun i ↦ ?_
    exact (Measure.quasiMeasurePreserving_smul μ (hu i).ne').ae
      ((measurePreserving_add_left μ z).quasiMeasurePreserving.ae hg)
  exact Measure.exists_mem_of_measure_ne_zero_of_ae (hU.measure_pos μ hne).ne'
    (ae_restrict_of_ae h)

namespace Slab

variable [Finite ι] (W : Slab E L ι)

/-- The single-sided bound, provided the transverse exceptional set is
spectrally null. The sign of the ray selects one of the two faces. -/
theorem one_face_bound (μ : Measure E) [μ.IsAddHaarMeasure]
    (hK : W.Describes K) (hP : Spectral P) (hM : Continuous M) (hγ : 0 ≤ γ)
    (hcmp : ∀ᵐ z ∂μ, ‖P (cutoff K z) - M z‖ ≤ γ)
    {s : L} (hz : P (W.bad s) = 0) {b : ℝ} (hb : b = 0 ∨ b = W.width) :
    ‖P (cutoff K (W.base s)) + P (W.face s b) - M (W.base s)‖ ≤ γ := by
  obtain ⟨u, -, hpos, hu⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hu' : Tendsto u atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall hpos⟩
  have hdir : ∃ n, ((0 < W.height n ∧ b = 0) ∨ (W.height n < 0 ∧ b = W.width)) ∧
      ∀ i, ‖P (cutoff K (W.base s + u i • n)) - M (W.base s + u i • n)‖ ≤ γ := by
    obtain ⟨d, hd⟩ := W.inward
    rcases hb with hl | hr
    · obtain ⟨n, hn, hg⟩ := good_ray μ (isOpen_lt continuous_const W.height.continuous)
        ⟨d, hd⟩ (W.base s) hpos hcmp
      exact ⟨n, Or.inl ⟨hn, hl⟩, hg⟩
    · have hneg : W.height (-d) < 0 := by simpa using hd
      obtain ⟨n, hn, hg⟩ := good_ray μ (isOpen_lt W.height.continuous continuous_const)
        ⟨-d, hneg⟩ (W.base s) hpos hcmp
      exact ⟨n, Or.inr ⟨hn, hr⟩, hg⟩
  obtain ⟨n, hn, hg⟩ := hdir
  let S := fun t : ℝ ↦ cutoff K (W.base s + t • n) \ W.bad s
  have heq : right S = cutoff K (W.base s) ∪ W.face s b := by
    ext θ
    have h := W.face_stable hK s hn θ
    constructor
    · intro hθ
      change ∀ᶠ t in 𝓝[>] (0 : ℝ), θ ∈ S t at hθ
      obtain ⟨_, ht, ht'⟩ := (hθ.and h).exists
      exact ht'.mp ht
    · intro hθ
      exact h.mono fun _ ht ↦ ht.mpr hθ
  have hst : ∀ θ, ∀ᶠ t in 𝓝[>] (0 : ℝ), θ ∈ S t ↔ θ ∈ right S := by
    rw [heq]
    exact W.face_stable hK s hn
  have hlim := hP.right_bound hM hγ hu' (z := fun t ↦ W.base s + t • n) (w := W.base s)
    (by fun_prop) (by simp) hst (fun i ↦ by
      refine ⟨(measurable_cutoff K _).diff (W.measurable_bad s), ?_⟩
      unfold S
      rw [hP.diff_null (measurable_cutoff K _) (W.measurable_bad s) hz]
      exact hg i)
  have hunion : P (cutoff K (W.base s) ∪ W.face s b) =
      P (cutoff K (W.base s)) + P (W.face s b) :=
    ContinuousLinearMap.ext (hP.union (measurable_cutoff K _) (W.measurable_face s b)
      (W.disjoint_face hK s hb))
  rw [← hunion, ← heq]
  exact hlim.2

/-- Equation (3) on almost the entire tangent plane, including points
outside the chosen facet. No inequality on the plane itself is assumed. -/
theorem ae_face_bounds [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [SeparableSpace H] (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure L) [ν.IsAddHaarMeasure]
    (hK : W.Describes K) (hP : Spectral P) (hM : Continuous M) (hγ : 0 ≤ γ)
    (hcmp : ∀ᵐ z ∂μ, ‖P (cutoff K z) - M z‖ ≤ γ) :
    ∀ᵐ s ∂ν,
      ‖P (cutoff K (W.base s)) + P (W.face s 0) - M (W.base s)‖ ≤ γ ∧
      ‖P (cutoff K (W.base s)) + P (W.face s W.width) - M (W.base s)‖ ≤ γ := by
  filter_upwards [W.ae_spectral_bad ν hP] with s hz
  exact ⟨W.one_face_bound μ hK hP hM hγ hcmp hz (Or.inl rfl),
    W.one_face_bound μ hK hP hM hγ hcmp hz (Or.inr rfl)⟩

#print axioms ae_face_bounds

end Slab
end Comparison
end KiwiLean.R403
