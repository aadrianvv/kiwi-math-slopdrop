import KiwiLean.PermutationCompression.Wave42_6SmallLower

namespace KiwiLean.Wave42_6
variable {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
local notation "E" => EuclideanSpace ℝ α

omit [DecidableEq α] in
def admissible (V : Submodule ℝ E) (p : ℕ) : Prop :=
  Module.finrank ℝ V=p ∧ V≤(ℝ ∙ (onesVector : E))ᗮ

noncomputable def compressionMean (V : Submodule ℝ E) : ℝ :=
  permMean (fun σ => ‖compression V σ‖)

noncomputable def worstMean (α : Type*) [Fintype α] [DecidableEq α] (p : ℕ) : ℝ :=
  sSup {z | ∃ V : Submodule ℝ (EuclideanSpace ℝ α), admissible V p ∧ z=compressionMean V}

theorem admissible_lower (hd : 2≤Fintype.card α) (hp1 : 0<p) (hp : p ≤ Fintype.card α-1) :
    ∃ V : Submodule ℝ E, admissible V p ∧
       (1:ℝ)/4096 * min 1 ((p:ℝ)/Real.sqrt (Fintype.card α)) ≤ compressionMean V := by
  by_cases hd' : 64≤Fintype.card α
  · by_cases h : (p:ℝ)≤Real.sqrt (Fintype.card α)/4
    · obtain ⟨V,hV1,hV2,hL⟩ := sparse_compression_lower hd' hp1 h
      refine ⟨V,⟨hV1,hV2⟩,?_⟩
      have H := mul_le_mul_of_nonneg_left (min_le_right 1 ((p:ℝ)/Real.sqrt (Fintype.card α)))
        (by norm_num : (0:ℝ)≤1/4096)
      have HS : (0 : ℝ) ≤ (p:ℝ)/Real.sqrt (Fintype.card α) := by positivity
      have J : (1:ℝ)/16 * ((p:ℝ)/Real.sqrt (Fintype.card α)) =
          (p:ℝ)/(16*Real.sqrt (Fintype.card α)) := by ring
      exact H.trans ((mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)/4096≤1/16) HS).trans
        (J.trans_le hL))
    · obtain ⟨V,hV1,hV2,hL⟩ := large_compression_lower hd' hp (lt_of_not_ge h)
      refine ⟨V,⟨hV1,hV2⟩,?_⟩
      have H := mul_le_mul_of_nonneg_left (min_le_left 1 ((p:ℝ)/Real.sqrt (Fintype.card α)))
        (by norm_num : (0:ℝ)≤1/4096)
      exact H.trans (by simpa [compressionMean] using (show (1:ℝ)/4096≤1/128 by norm_num).trans hL)
  · obtain ⟨V,hV1,hV2,hL⟩ := bounded_dimension_compression_lower hd (lt_of_not_ge hd') hp1 hp
    refine ⟨V,⟨hV1,hV2⟩,?_⟩
    have H := mul_le_mul_of_nonneg_left (min_le_left 1 ((p:ℝ)/Real.sqrt (Fintype.card α)))
      (by norm_num : (0:ℝ)≤1/4096)
    exact H.trans (by simpa [compressionMean] using hL)

theorem worstMean_order (hd : 2≤Fintype.card α) (hp1 : 0<p) (hp : p ≤ Fintype.card α-1) :
    (1:ℝ)/4096 * min 1 ((p:ℝ)/Real.sqrt (Fintype.card α)) ≤ worstMean α p ∧
    worstMean α p ≤ 2 * min 1 ((p:ℝ)/Real.sqrt (Fintype.card α)) := by
  unfold worstMean
  obtain ⟨V,hV,hL⟩ := admissible_lower hd hp1 hp
  have B {W : Submodule ℝ E} (hW : admissible W p) :
      compressionMean W ≤ min 1 ((p:ℝ)/Real.sqrt ((Fintype.card α : ℝ)-1)) := by
    have H := mean_norm_upper hW.2 hd
    rwa [hW.1] at H
  have HB : BddAbove {z | ∃ W : Submodule ℝ E, admissible W p ∧ z = compressionMean W} :=
    ⟨1,by rintro z ⟨W,hW,rfl⟩; exact (B hW).trans (min_le_left _ _)⟩
  refine ⟨hL.trans (le_csSup HB ⟨V,hV,rfl⟩),?_⟩
  have HN : ({z | ∃ W : Submodule ℝ E, admissible W p ∧ z = compressionMean W} : Set ℝ).Nonempty :=
    ⟨compressionMean V,V,hV,rfl⟩
  apply csSup_le HN
  rintro z ⟨W,hW,rfl⟩
  refine (B hW).trans ?_
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
  apply le_min
  · exact (min_le_left _ _).trans (by norm_num)
  · refine (min_le_right _ _).trans ?_
    have hD : (2:ℝ) ≤ Fintype.card α := by exact_mod_cast hd
    have hP : (0:ℝ)≤p := by positivity
    have hD0 : (0 : ℝ) < Fintype.card α := by linarith
    have hD1 : (0 : ℝ) < (Fintype.card α : ℝ)-1 := by linarith
    have H : Real.sqrt (Fintype.card α) ≤ 2*Real.sqrt ((Fintype.card α : ℝ)-1) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt hD0.le,Real.sq_sqrt hD1.le]
      linarith
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hD1) (Real.sqrt_pos.mpr hD0)).mpr
    nlinarith [mul_le_mul_of_nonneg_left H hP]

#print axioms worstMean_order
end KiwiLean.Wave42_6
