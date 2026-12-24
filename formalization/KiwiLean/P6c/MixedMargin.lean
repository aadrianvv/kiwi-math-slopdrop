import Mathlib

/-! Quantitative product loss on the reflected weak-label box. -/
namespace KiwiLean.P6c
open Finset

private theorem lost_fraction (D : ℝ) (hD : 0 ≤ D) (hD' : D < 1) (k : ℕ) :
    (k:ℝ)*D/(1+(k:ℝ)*D) ≤ 1-(1-D)^k := by
  have ha : 0 < 1-D := sub_pos.mpr hD'
  have hinv : 1+D ≤ (1-D)⁻¹ := by
    rw [← one_div,le_div_iff₀ ha]
    nlinarith only [sq_nonneg D]
  have h := (one_add_mul_le_pow (show (-2:ℝ) ≤ D by linarith) k).trans
    (pow_le_pow_left₀ (by linarith : 0 ≤ 1+D) hinv k)
  rw [inv_pow,← one_div] at h
  have hh := (le_div_iff₀ (pow_pos ha k)).mp h
  have hp : 0 < 1+(k:ℝ)*D := by positivity
  apply (div_le_iff₀ hp).mpr
  nlinarith only [hh]

/-- At least half the relaxed normalized mass survives on the low-label
box. Each common leaf incurs a loss of at least one mesh unit, giving
the stated uniform product gap. -/
theorem mixed_box_product_gap {B : Type} [Fintype B] [DecidableEq B]
    (H : Finset B) (n : ℕ) (hn : 0<n) (hN : Fintype.card B ≤ n)
    (R M : B → ℝ)
    (hRlo : ∀ b, 1-2/(4*(n:ℝ)) ≤ R b) (hRhi : ∀ b, R b ≤ 1)
    (hMlo : ∀ b, 0 ≤ M b) (hMhi : ∀ b, M b ≤ R b)
    (hLoss : ∀ b ∈ H, M b ≤ R b-1/(4*(n:ℝ))) :
    (H.card:ℝ)/(2*(4*(n:ℝ)+H.card)) ≤ (∏ b, R b) - ∏ b, M b := by
  classical
  let D := 1/(4*(n:ℝ))
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hD₀ : 0 ≤ D := by positivity
  have hD_small : D ≤ 1/4 := by
    dsimp [D]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  have hD₁ : D<1 := by linarith
  have hdEq : 2/(4*(n:ℝ)) = 2*D := by dsimp [D]; ring
  have hR' (b : B) : 1-2*D ≤ R b := by rw [← hdEq]; exact hRlo b
  let w (b : B) := if b∈H then 1-D else 1
  have h₁ : (∏ b, M b) ≤ (∏ b, R b) * (1-D)^H.card := by
    have H₁ : (∏ b, M b) ≤ ∏ b, R b*w b := by
      apply Finset.prod_le_prod₀ (fun b _ ↦ hMlo b)
      intro b _
      by_cases hb : b∈H
      · have hb' := hLoss b hb
        change M b ≤ R b-D at hb'
        simp only [w,ite_eq_left hb]
        nlinarith only [hb',mul_nonneg hD₀ (sub_nonneg.mpr (hRhi b))]
      · simpa [w,hb] using hMhi b
    rw [Finset.prod_mul_distrib] at H₁
    simpa only [w,Finset.prod_ite_mem,Finset.prod_const,Finset.univ_inter] using H₁
  have h₂ : (1/2:ℝ) ≤ ∏ b, R b := by
    have Hd : (n:ℝ)*D = 1/4 := by dsimp [D]; field_simp
    have hcard : (Fintype.card B:ℝ) ≤ n := by exact_mod_cast hN
    have Hmul := mul_le_mul_of_nonneg_right hcard hD₀
    calc
      _ ≤ 1+(Fintype.card B:ℝ)*(-2*D) := by linarith
      _ ≤ (1+(-2*D))^Fintype.card B :=
        one_add_mul_le_pow (by linarith) _
      _ = ∏ _ : B, (1-2*D) := by simp [sub_eq_add_neg,neg_mul]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) (fun b _ ↦ hR' b)
  have h₃ := lost_fraction D hD₀ hD₁ H.card
  have hrw : (H.card:ℝ)/(2*(4*(n:ℝ)+H.card)) =
      (1/2)*((H.card:ℝ)*D/(1+(H.card:ℝ)*D)) := by
    dsimp [D]
    field_simp
  have h₄ : 0 ≤ 1-(1-D)^H.card :=
    (div_nonneg (by positivity) (by positivity)).trans h₃
  rw [hrw]
  calc
    _ ≤ (1/2)*(1-(1-D)^H.card) := mul_le_mul_of_nonneg_left h₃ (by norm_num)
    _ ≤ (∏ b, R b)*(1-(1-D)^H.card) := mul_le_mul_of_nonneg_right h₂ h₄
    _ ≤ _ := by linarith only [h₁]

#print axioms mixed_box_product_gap

/-- The box inequality specialized to the reflected lower/upper label
maxima, normalized by the number of labels in the mesh. -/
theorem mixed_box_interval_loss {B : Type} [Fintype B] [DecidableEq B]
    (H : Finset B) (n : ℕ) (hn : 0<n) (hN : Fintype.card B ≤ n)
    (L U : B → ℝ)
    (hL : ∀ b, 0 ≤ L b ∧ L b ≤ 2/(4*(n:ℝ)))
    (hU : ∀ b, 0 ≤ U b ∧ U b ≤ 2/(4*(n:ℝ)))
    (hcommon : ∀ b ∈ H, 1/(4*(n:ℝ)) ≤ L b ∧ 1/(4*(n:ℝ)) ≤ U b) :
    (H.card:ℝ)/(2*(4*(n:ℝ)+H.card)) ≤
      (∏ b, (1-max (L b) (U b))) - ∏ b, max 0 (1-L b-U b) := by
  let R b := 1-max (L b) (U b)
  let M b := max 0 (1-L b-U b)
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hD : 2/(4*(n:ℝ)) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*(n:ℝ))).mpr
    linarith
  have hM (b : B) : M b = 1-L b-U b := by
    apply max_eq_right
    linarith [(hL b).2,(hU b).2]
  refine mixed_box_product_gap H n hn hN R M ?_ ?_ ?_ ?_ ?_
  · intro b
    exact sub_le_sub_left (max_le (hL b).2 (hU b).2) _
  · intro b
    exact sub_le_self _ ((hL b).1.trans (le_max_left _ _))
  · intro b
    exact le_max_left _ _
  · intro b
    rw [hM]
    dsimp [R]
    apply le_of_sub_nonneg
    have H₁ := max_le (le_add_of_nonneg_right (hU b).1) (le_add_of_nonneg_left (hL b).1)
    linarith
  · intro b hb
    rw [hM]
    dsimp [R]
    obtain ⟨hl,hu⟩ := hcommon b hb
    by_cases h : L b ≤ U b
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left (le_of_not_ge h)]
      linarith

#print axioms mixed_box_interval_loss
end KiwiLean.P6c
