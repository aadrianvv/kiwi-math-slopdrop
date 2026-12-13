module

public import KiwiLean.P16a.ThinBounds

/-! Uniform deterministic thinning at the polynomial scale. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real

variable {ι : Type} [DecidableEq ι] {b θ η δ : ℝ}

omit [DecidableEq ι] in
private theorem image_floor_bound {E : Finset ι} {x : ι → ℕ} {u : ℝ}
    (h : ∀ i ∈ E, 1 ≤ x i ∧ (x i:ℝ) ≤ u) :
    (E.image x).card ≤ ⌊u⌋₊ := by
  have hs : E.image x ⊆ Icc 1 ⌊u⌋₊ := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_Icc.mpr ⟨(h i hi).1,Nat.le_floor (h i hi).2⟩
  simpa [Nat.card_Icc] using card_le_card hs

/-- All profiles satisfying the padded thinning criterion with margin `η`
are handled by the same threshold. The later positions need no ordering. -/
theorem thin_buckets_of_large (J : ℕ) (hb : 0 < b) (hθ : θ ≤ 1) (hδ : 0 < δ)
    (hmargin : (2*(J:ℝ)+4)*δ ≤ η)
    {n : ℕ} (hn : Thin.Large J δ n) :
    ∀ (E : Finset ι) (P : ι → Finset ℕ) (x y : ι → ℕ)
      (p : ι → Fin J → ℕ) (α β : ℝ) (a : Fin J → ℝ),
      β ≤ α → α ≤ θ-η → thinningCost univ a α β b ≤ θ-η →
      (n:ℝ)^(θ-δ) ≤ E.card →
      (∀ i ∈ E, 1 ≤ x i ∧ (x i:ℝ) ≤ (n:ℝ)^(α+δ)) →
      (∀ i ∈ E, 1 ≤ y i ∧ (y i:ℝ) ≤ (n:ℝ)^(β+δ)) →
      (∀ i ∈ E, ∀ j, 1 ≤ p i j ∧ (p i j:ℝ) ≤ (n:ℝ)^(a j+δ)) →
      (∀ i ∈ E, P i ⊆ {x i,y i} ∪ Icc 1 ⌊(n:ℝ)^b⌋₊ ∪ univ.image (p i)) →
      ∃ A ⊆ E, (A.biUnion P).card + ⌊(n:ℝ)^b⌋₊ ≤ A.card ∧
        (A.card:ℝ) ≤ (n:ℝ)^(b+δ) := by
  intro E P x y p α β a hβα hα hcost he hx hy hp hs
  let X := max α b
  let Y := max β b
  let v := ⌊(n:ℝ)^(X+δ)⌋₊
  let w := ⌊(n:ℝ)^(Y+δ)⌋₊
  let L := ⌊(n:ℝ)^b⌋₊
  let R := Icc 1 L
  let S (j : Fin J) := Icc 1 ⌊(n:ℝ)^(a j+δ)⌋₊
  let K (j : Fin J) := ⌊(n:ℝ)^(max (a j-b) 0 + 2*δ)⌋₊
  have hxy : Y ≤ X := max_le_max hβα le_rfl
  have hyb : b ≤ Y := le_max_right _ _
  have hxθ : X ≤ θ-η := by
    apply max_le hα
    have ht : 0 ≤ ∑ j, max (a j-b) 0 := sum_nonneg fun _ _ => le_max_right _ _
    unfold thinningCost at hcost
    linarith only [ht,hcost,le_max_right α b,le_max_right β b]
  have hδ' : 4*δ ≤ η := by
    linarith only [hmargin,mul_nonneg (Nat.cast_nonneg (α := ℝ) J) hδ.le]
  have hv : 0 < v := Nat.floor_pos.mpr
    (one_le_rpow hn.one (by linarith only [hb,hδ,hxy,hyb] : 0 ≤ X+δ))
  have hw : 0 < w := Nat.floor_pos.mpr
    (one_le_rpow hn.one (by linarith only [hb,hδ,hyb] : 0 ≤ Y+δ))
  have hk (j : Fin J) : 0 < K j := Nat.floor_pos.mpr
    (one_le_rpow hn.one (add_nonneg (le_max_right _ _) (by positivity)))
  have hx' : (E.image x).card ≤ v := (image_floor_bound hx).trans
    (Nat.floor_mono (rpow_le_rpow_of_exponent_le hn.one
      (add_le_add_left (le_max_left α b) _)))
  have hy' : (E.image y).card ≤ w := (image_floor_bound hy).trans
    (Nat.floor_mono (rpow_le_rpow_of_exponent_le hn.one
      (add_le_add_left (le_max_left β b) _)))
  have hS (j : Fin J) : (S j).card ≤ K j * L := by
    rw [show S j = _ from rfl, Nat.card_Icc, Nat.add_sub_cancel]
    exact hn.pool hb hδ (a j)
  have hp' (i : ι) (hi : i ∈ E) (j : Fin J) : p i j ∈ S j :=
    mem_Icc.mpr ⟨(hp i hi j).1,Nat.le_floor (hp i hi j).2⟩
  have hv' : (v:ℝ) ≤ (n:ℝ)^(X+δ) := Nat.floor_le (rpow_pos_of_pos hn.pos _).le
  have hw' : (w:ℝ) ≤ (n:ℝ)^(Y+δ) := Nat.floor_le (rpow_pos_of_pos hn.pos _).le
  have h4 : 4 ≤ (n:ℝ)^δ := by linarith only [hn.sixteen]
  have he' : 4*v ≤ E.card := by
    have hu := mul_le_mul h4 hv' (Nat.cast_nonneg _) (rpow_pos_of_pos hn.pos _).le
    rw [← rpow_add hn.pos] at hu
    exact_mod_cast hu.trans ((rpow_le_rpow_of_exponent_le hn.one
      (by linarith only [hδ,hδ',hxθ] : δ + (X+δ) ≤ θ-δ)).trans he)
  have hcol : (n:ℝ)^(Y+2*δ) ≤ colorBound E.card v (∏ j, K j) :=
    hn.color_lower hδ hmargin hxy hcost he hv' (hn.colors a b) hv (prod_pos fun j _ => hk j)
  have hcw : 4*(w:ℝ) ≤ colorBound E.card v (∏ j, K j) := by
    apply le_trans _ hcol
    rw [show Y+2*δ = δ+(Y+δ) by ring, rpow_add hn.pos]
    exact mul_le_mul h4 hw' (Nat.cast_nonneg _) (rpow_pos_of_pos hn.pos _).le
  have hcr : 8*((L + R.card + 2*(Fintype.card (Fin J)*L) : ℕ):ℝ) ≤
      colorBound E.card v (∏ j, K j) := by
    have hL : (L:ℝ) ≤ (n:ℝ)^b := Nat.floor_le (rpow_pos_of_pos hn.pos _).le
    have hr : R.card = L := by simp [R,Nat.card_Icc]
    rw [hr,Fintype.card_fin]
    push_cast
    apply le_trans _ hcol
    calc
      _ = 16*((J:ℝ)+1)*L := by ring
      _ ≤ (n:ℝ)^δ * (n:ℝ)^b :=
        mul_le_mul hn.power hL (Nat.cast_nonneg _) (rpow_pos_of_pos hn.pos _).le
      _ ≤ _ := by
        rw [← rpow_add hn.pos]
        exact rpow_le_rpow_of_exponent_le hn.one (by linarith only [hδ,hyb])
  obtain ⟨A,hA,hgain,hsize⟩ := thin_buckets E x y P R S p K hv hk hx' hy' he' hS hp' hs hcw hcr
  refine ⟨A,hA,hgain,hsize.trans (hn.cost b hw ?_)⟩
  exact hw'.trans ((rpow_le_rpow_of_exponent_le hn.one
    (by linarith only [hxy,hxθ,hθ,hδ,hδ'] : Y+δ ≤ 1)).trans_eq (rpow_one _))

/-- All profiles satisfying the padded thinning criterion with margin `η`
are handled by the same threshold. The later positions need no ordering. -/
theorem eventually_thin_buckets (J : ℕ) (hb : 0 < b) (hθ : θ ≤ 1) (hδ : 0 < δ)
    (hmargin : (2*(J:ℝ)+4)*δ ≤ η) :
    ∀ᶠ n : ℕ in atTop, ∀ (E : Finset ι) (P : ι → Finset ℕ) (x y : ι → ℕ)
      (p : ι → Fin J → ℕ) (α β : ℝ) (a : Fin J → ℝ),
      β ≤ α → α ≤ θ-η → thinningCost univ a α β b ≤ θ-η →
      (n:ℝ)^(θ-δ) ≤ E.card →
      (∀ i ∈ E, 1 ≤ x i ∧ (x i:ℝ) ≤ (n:ℝ)^(α+δ)) →
      (∀ i ∈ E, 1 ≤ y i ∧ (y i:ℝ) ≤ (n:ℝ)^(β+δ)) →
      (∀ i ∈ E, ∀ j, 1 ≤ p i j ∧ (p i j:ℝ) ≤ (n:ℝ)^(a j+δ)) →
      (∀ i ∈ E, P i ⊆ {x i,y i} ∪ Icc 1 ⌊(n:ℝ)^b⌋₊ ∪ univ.image (p i)) →
      ∃ A ⊆ E, (A.biUnion P).card + ⌊(n:ℝ)^b⌋₊ ≤ A.card ∧
        (A.card:ℝ) ≤ (n:ℝ)^(b+δ) := by
  filter_upwards [Thin.eventually_large J hδ] with n hn
  exact thin_buckets_of_large J hb hθ hδ hmargin hn

end KiwiLean.P16a
