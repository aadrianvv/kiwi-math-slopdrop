import KiwiLean.R403CutQuantiles
import KiwiLean.R403MatchedCuts

/-! # R403 §6: direction-by-direction equality in Brunn–Minkowski

The two bodies have equal volume, as does their midpoint sum. The two
pairs of complementary half-bodies cut at matching masses use up this
entire volume. Applying the same inequality at two different levels gives
the discrete matched-cut condition, hence matching one-dimensional
distributions up to translation.
-/
set_option autoImplicit false

open MeasureTheory Set Module
open scoped ENNReal Pointwise

noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} {f : E →L[ℝ] ℝ} {a b : ℝ}

theorem mem_halfSum_levels (ha : a ∈ f '' A) (hb : b ∈ f '' B) :
    (a+b)/2 ∈ f '' halfSum A B := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  refine ⟨_,mem_halfSum hx hy,?_⟩
  rw [map_smul,map_add,smul_eq_mul]
  ring

theorem halfSum_cut_subset (A B : Set E) (f : E →L[ℝ] ℝ) (a b : ℝ) :
    halfSum (lowerCut A f a) (lowerCut B f b) ⊆ lowerCut (halfSum A B) f ((a+b)/2) := by
  rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
  refine ⟨mem_halfSum hx.1 hy.1,?_⟩
  rw [map_smul,map_add,smul_eq_mul]
  linarith [hx.2,hy.2]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem cut_halfSum_bound (hd : 0 < finrank ℝ E) (hA : IsCompact A) (hB : IsCompact B)
    (ha : a ∈ f '' A) (hb : b ∈ f '' B) :
    (volumeRoot μ (lowerCut A f a) + volumeRoot μ (lowerCut B f b))/2 ≤
      volumeRoot μ (lowerCut (halfSum A B) f ((a+b)/2)) :=
  (volumeRoot_halfSum μ hd (lowerCut_compact hA f a) (lowerCut_compact hB f b)
    (lowerCut_nonempty ha) (lowerCut_nonempty hb)).trans
    (volumeRoot_mono μ (halfSum_cut_subset A B f a b)
      (lowerCut_compact (isCompact_halfSum hA hB) f _).measure_ne_top)

private theorem paired_cut_ge (hd : 0 < finrank ℝ E) (hA : IsCompact A) (hB : IsCompact B)
    (ha : a ∈ f '' A) (hb : b ∈ f '' B)
    (he : μ.real (lowerCut A f a) = μ.real (lowerCut B f b)) :
    μ.real (lowerCut A f a) ≤ μ.real (lowerCut (halfSum A B) f ((a+b)/2)) := by
  have hr : volumeRoot μ (lowerCut A f a) = volumeRoot μ (lowerCut B f b) := by
    unfold volumeRoot
    rw [he]
  have hw := cut_halfSum_bound μ hd hA hB ha hb
  rw [← hr,add_self_div_two] at hw
  simpa only [volumeRoot_pow μ hd] using
    pow_le_pow_left₀ (volumeRoot_nonneg μ _) hw (finrank ℝ E)

/-- Matching lower cuts and matching upper cuts are simultaneously sharp. -/
theorem paired_cut_eq (hd : 0 < finrank ℝ E) (hA : IsCompact A) (hB : IsCompact B)
    (hAB : μ.real B = μ.real A) (hD : μ.real (halfSum A B) = μ.real A) (hf : f ≠ 0)
    (ha : a ∈ f '' A) (hb : b ∈ f '' B)
    (he : volumeRoot μ (lowerCut A f a) = volumeRoot μ (lowerCut B f b)) :
    volumeRoot μ (lowerCut (halfSum A B) f ((a+b)/2)) = volumeRoot μ (lowerCut A f a) := by
  have hmass : μ.real (lowerCut A f a) = μ.real (lowerCut B f b) := by
    rw [← volumeRoot_pow μ hd, ← volumeRoot_pow μ hd (lowerCut B f b),he]
  have hma := lowerCut_add_opposite μ hA hf a
  have hmb := lowerCut_add_opposite μ hB hf b
  have hmd := lowerCut_add_opposite μ (isCompact_halfSum hA hB) hf ((a+b)/2)
  have ha' : -a ∈ (-f) '' A := by
    obtain ⟨x,hx,hx'⟩ := ha
    exact ⟨x,hx,congrArg Neg.neg hx'⟩
  have hb' : -b ∈ (-f) '' B := by
    obtain ⟨x,hx,hx'⟩ := hb
    exact ⟨x,hx,congrArg Neg.neg hx'⟩
  have hlo := paired_cut_ge μ hd hA hB ha hb hmass
  have hhi := paired_cut_ge μ hd hA hB ha' hb' (by linarith)
  rw [show (-a + -b)/2 = -((a+b)/2) by ring] at hhi
  unfold volumeRoot
  exact congrArg (fun z : ℝ => z ^ (finrank ℝ E : ℝ)⁻¹) (by linarith)

theorem interior_nonempty_of_volume_pos (hA : IsCompact A) (hc : Convex ℝ A)
    (hp : 0 < μ.real A) : (interior A).Nonempty := by
  by_contra! h
  have hz := hc.addHaar_frontier μ
  rw [frontier,hA.isClosed.closure_eq,h,sdiff_empty] at hz
  simp [Measure.real,hz] at hp

private theorem eq_of_shifted_quantiles {F G u v : ℝ → ℝ} {R δ : ℝ}
    (hF : Monotone F) (hG : Monotone G)
    (hlo : ∀ t, F t ∈ Icc 0 R) (hhi : ∀ t, G t ∈ Icc 0 R)
    (hu : ∀ s ∈ Icc 0 R, F (u s) = s) (hv : ∀ s ∈ Icc 0 R, G (v s) = s)
    (he : ∀ s ∈ Icc 0 R, v s - u s = δ) (t : ℝ) :
    F t = G (t + δ) := by
  rcases lt_trichotomy (F t) (G (t+δ)) with h|h|h
  · obtain ⟨s,h₁,h₂⟩ := exists_between h
    have hs : s ∈ Icc 0 R := ⟨(hlo t).1.trans h₁.le,h₂.le.trans (hhi _).2⟩
    have ht : t < u s := lt_of_not_ge fun hn => h₁.not_ge ((hu s hs).symm.le.trans (hF hn))
    exact (h₂.not_ge ((hG (show t+δ ≤ v s by linarith [he s hs])).trans_eq (hv s hs))).elim
  · exact h
  · obtain ⟨s,h₁,h₂⟩ := exists_between h
    have hs : s ∈ Icc 0 R := ⟨(hhi _).1.trans h₁.le,h₂.le.trans (hlo t).2⟩
    have ht : t+δ < v s := lt_of_not_ge fun hn => h₁.not_ge ((hv s hs).symm.le.trans (hG hn))
    exact (h₂.not_ge ((hF (show t ≤ u s by linarith [he s hs])).trans_eq (hu s hs))).elim

/-- All offsets have the same shift, including levels outside the body. -/
theorem cut_shift_of_halfSum_eq (hd : 0 < finrank ℝ E) (hA : IsCompact A) (hB : IsCompact B)
    (hcA : Convex ℝ A) (hcB : Convex ℝ B) (hi : (interior A).Nonempty)
    (hAB : μ.real B = μ.real A) (hD : μ.real (halfSum A B) = μ.real A) (hf : f ≠ 0) :
    ∃ δ : ℝ, ∀ t : ℝ, μ.real (lowerCut A f t) = μ.real (lowerCut B f (t+δ)) := by
  have hp := body_volume_pos μ hi hA.measure_ne_top
  have hiB := interior_nonempty_of_volume_pos μ hB hcB (hAB.symm ▸ hp)
  have hcD : Convex ℝ (halfSum A B) := (hcA.add hcB).smul _
  have hkD := isCompact_halfSum hA hB
  have hiD := interior_nonempty_of_volume_pos μ hkD hcD (hD.symm ▸ hp)
  have he : volumeRoot μ B = volumeRoot μ A := by unfold volumeRoot; rw [hAB]
  obtain ⟨u,huc,hu⟩ := exists_cut_quantile μ hd hA hcA hi hf
  obtain ⟨v,hvc,hv⟩ := exists_cut_quantile μ hd hB hcB hiB hf
  rw [he] at hvc hv
  let R := volumeRoot μ A
  have hmix : ∀ s ∈ Icc 0 R, ∀ t ∈ Icc 0 R,
      u ((s+t)/2) + v ((s+t)/2) ≤ u s + v t := by
    intro s hs t ht
    let r := (s+t)/2
    have hr : r ∈ Icc 0 R := by
      unfold r
      constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]
    have hm := paired_cut_eq μ hd hA hB hAB hD hf (hu r hr).1 (hv r hr).1
      ((hu r hr).2.trans (hv r hr).2.symm)
    have hw := cut_halfSum_bound μ hd hA hB (hu s hs).1 (hv t ht).1
    rw [(hu s hs).2,(hv t ht).2] at hw
    have hle := (lowerCut_strict μ hd hkD hcD hiD f).le_iff_le
      (mem_halfSum_levels (hu r hr).1 (hv r hr).1)
      (mem_halfSum_levels (hu s hs).1 (hv t ht).1)
    exact (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mp
      (hle.mp ((hm.trans (hu r hr).2).le.trans hw))
  refine ⟨v 0-u 0,fun t => ?_⟩
  have hq := eq_of_shifted_quantiles (lowerCut_mass_mono μ hA f) (lowerCut_mass_mono μ hB f)
    (u := u) (v := v) (R := R)
    (fun s => ⟨volumeRoot_nonneg μ _,volumeRoot_mono μ (lowerCut_subset _ _ _) hA.measure_ne_top⟩)
    (fun s => ⟨volumeRoot_nonneg μ _,(volumeRoot_mono μ (lowerCut_subset _ _ _)
      hB.measure_ne_top).trans_eq he⟩)
    (fun s hs => (hu s hs).2) (fun s hs => (hv s hs).2)
    (fun _ hs => matched_cut_constant huc hvc hmix hs) t
  simpa only [volumeRoot_pow μ hd] using congrArg (fun z : ℝ => z ^ finrank ℝ E) hq

end KiwiLean.R403
end

