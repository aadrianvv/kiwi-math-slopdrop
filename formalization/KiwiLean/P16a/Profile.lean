module

public import KiwiLean.P16a.ProfileCore

/-! Simultaneous logarithmic bucketing for the thinning lemma. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset

namespace Profile

private lemma large_fiber {ι κ : Type} [DecidableEq κ] {E : Finset ι}
    (hne : E.Nonempty) (f : ι → κ) (T : Finset κ) (hf : ∀ i ∈ E, f i ∈ T) :
    ∃ i ∈ E, E.card ≤ T.card * (E.filter fun j => f j = f i).card := by
  obtain ⟨i, hi, hmax⟩ := E.exists_max_image (fun i => (E.filter fun j => f j = f i).card) hne
  refine ⟨i, hi, ?_⟩
  rw [Nat.mul_comm]
  refine card_le_mul_card_image_of_maps_to hf _ ?_
  intro t _
  rcases (E.filter fun j => f j = t).eq_empty_or_nonempty with h | ⟨j,hj⟩
  · rw [h, card_empty]; exact Nat.zero_le _
  obtain ⟨hjE, rfl⟩ := mem_filter.mp hj
  exact hmax j hjE

private lemma close {x y δ : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y)
    (he : ⌊x / δ⌋₊ = ⌊y / δ⌋₊) : x ≤ y + δ := by
  have hx := Nat.lt_floor_add_one (x/δ)
  rw [he] at hx
  have h := hx.trans_le (add_le_add_left (Nat.floor_le (div_nonneg hy hδ.le)) _)
  rw [div_lt_iff₀ hδ, add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at h
  exact h.le

end Profile
open Profile

/-- Select a common profile by recording the bins of the two largest
entries and of every padded tail entry. Exponents come from a single
representative, preserving their order and the full product budget. -/
theorem Profile.select {ι : Type} {E : Finset ι} {P : ι → Finset ℕ}
    {n : ℕ} {b θ η δ B : ℝ} (hn : 2 ≤ n) (hb : 0 < b) (hη : 0 < η)
    (hηθ : η ≤ θ) (hθ : θ ≤ 1) (hδ : 0 < δ)
    (hp : ∀ i ∈ E, ∀ z ∈ P i, 1 ≤ z ∧ (z:ℝ) ≤ (n:ℝ)^(θ-η))
    (hbudget : ∀ i ∈ E, ∑ z ∈ P i, weight n z ≤ B)
    (R : ℝ → ℝ → (Fin ⌈B/b⌉₊ → ℝ) → Prop) (hz : R 0 0 (fun _ => 0))
    (hR : ∀ i ∈ E, ∀ x y p, Pieces n b (θ-η) (P i) (J := ⌈B/b⌉₊) x y p →
      R (weight n x) (weight n y) (fun j => weight n (p j))) :
    let J := ⌈B/b⌉₊
    ∃ (A : Finset ι) (x y : ι → ℕ) (p : ι → Fin J → ℕ) (α β : ℝ) (a : Fin J → ℝ),
      A ⊆ E ∧ E.card ≤ (⌈1/δ⌉₊+2)^(J+2)*A.card ∧
      0 ≤ β ∧ β ≤ α ∧ α ≤ θ-η ∧ (∀ j, 0 ≤ a j ∧ a j ≤ β) ∧ R α β a ∧
      (∀ i ∈ A, 1 ≤ x i ∧ (x i:ℝ) ≤ (n:ℝ)^(α+δ)) ∧
      (∀ i ∈ A, 1 ≤ y i ∧ (y i:ℝ) ≤ (n:ℝ)^(β+δ)) ∧
      (∀ i ∈ A, ∀ j, 1 ≤ p i j ∧ (p i j:ℝ) ≤ (n:ℝ)^(a j+δ)) ∧
      ∀ i ∈ A, P i ⊆ {x i,y i} ∪ Icc 1 ⌊(n:ℝ)^b⌋₊ ∪ univ.image (p i) := by
  classical
  intro J
  rcases E.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, fun _ => 1, fun _ => 1, fun _ _ => 1, 0, 0, fun _ => 0, ?_⟩
    simpa [sub_nonneg.mpr hηθ] using hz
  choose! x y p hs using fun i hi => decompose hn hb (sub_nonneg.mpr hηθ) (hp i hi) (hbudget i hi)
  let K := ⌈1/δ⌉₊ + 2
  let T := range K ×ˢ (range K ×ˢ Fintype.piFinset (fun _ : Fin J => range K))
  let bin (z : ℕ) := ⌊weight n z / δ⌋₊
  let f (i : ι) := (bin (x i), bin (y i), fun j => bin (p i j))
  have hT : T.card = K^(J+2) := by
    simp only [T, card_product, card_range, Fintype.card_piFinset, prod_const,
      card_univ, Fintype.card_fin, pow_add, sq]
    ac_rfl
  have hbin (z : ℕ) (hz : weight n z ≤ θ-η) : bin z ∈ range K := by
    have hu := Nat.floor_mono (div_le_div_of_nonneg_right (show weight n z ≤ 1 by linarith) hδ.le)
    have ht := hu.trans (Nat.floor_le_ceil _)
    exact mem_range.mpr (by unfold K bin; omega)
  have hf (i : ι) (hi : i ∈ E) : f i ∈ T := by
    have h := hs i hi
    have hy := h.y_le.trans h.x_le
    exact mem_product.mpr ⟨hbin _ h.x_le, mem_product.mpr ⟨hbin _ hy,
      Fintype.mem_piFinset.mpr fun j => hbin _ ((h.p_le j).trans hy)⟩⟩
  obtain ⟨r,hr,hcard⟩ := large_fiber hne f T hf
  rw [hT] at hcard
  have h := hs r hr
  have hbound {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (he : bin u = bin v) :
      1 ≤ u ∧ (u:ℝ) ≤ (n:ℝ)^(weight n v + δ) :=
    ⟨hu, (weight_le_iff hn hu).mp (close hδ (weight_nonneg hn hv) he)⟩
  refine ⟨E.filter (fun i => f i = f r), x, y, p, weight n (x r), weight n (y r),
    fun j => weight n (p r j), filter_subset _ _, hcard, weight_nonneg hn h.y_pos, h.y_le,
    h.x_le, fun j => ⟨weight_nonneg hn (h.p_pos j), h.p_le j⟩, hR r hr _ _ _ h, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    exact hbound (hs i hi).x_pos h.x_pos (congrArg Prod.fst he)
  · intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    exact hbound (hs i hi).y_pos h.y_pos (congrArg (fun z => z.2.1) he)
  · intro i hi j
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    exact hbound ((hs i hi).p_pos j) (h.p_pos j) (congrArg (fun z => z.2.2 j) he)
  · exact fun i hi => (hs i (mem_filter.mp hi).1).cover

/-- The profile estimate for supports with product at most n. -/
theorem exists_profile {ι : Type} {E : Finset ι} {P : ι → Finset ℕ}
    {n : ℕ} {b θ η δ : ℝ} (hn : 2 ≤ n) (hb : 0 < b) (hη : 0 < η)
    (hηθ : η ≤ θ) (hθ : θ ≤ 1) (hδ : 0 < δ)
    (hp : ∀ i ∈ E, ∀ z ∈ P i, 1 ≤ z ∧ (z:ℝ) ≤ (n:ℝ)^(θ-η))
    (hprod : ∀ i ∈ E, ∏ z ∈ P i, z ≤ n) :
    let J := ⌈1/b⌉₊
    ∃ (A : Finset ι) (x y : ι → ℕ) (p : ι → Fin J → ℕ) (α β : ℝ) (a : Fin J → ℝ),
      A ⊆ E ∧ E.card ≤ (⌈1/δ⌉₊+2)^(J+2)*A.card ∧
      0 ≤ β ∧ β ≤ α ∧ α ≤ θ-η ∧ (∀ j, 0 ≤ a j ∧ a j ≤ β) ∧ α+β+∑ j, a j ≤ 1 ∧
      (∀ i ∈ A, 1 ≤ x i ∧ (x i:ℝ) ≤ (n:ℝ)^(α+δ)) ∧
      (∀ i ∈ A, 1 ≤ y i ∧ (y i:ℝ) ≤ (n:ℝ)^(β+δ)) ∧
      (∀ i ∈ A, ∀ j, 1 ≤ p i j ∧ (p i j:ℝ) ≤ (n:ℝ)^(a j+δ)) ∧
      ∀ i ∈ A, P i ⊆ {x i,y i} ∪ Icc 1 ⌊(n:ℝ)^b⌋₊ ∪ univ.image (p i) := by
  have hw (i) (hi : i ∈ E) : ∑ z ∈ P i, weight n z ≤ 1 :=
    weight_sum hn (fun z hz => (hp i hi z hz).1) (hprod i hi)
  exact Profile.select hn hb hη hηθ hθ hδ hp hw (fun α β a => α+β+∑ j, a j ≤ 1)
    (by simp) (fun i hi _ _ _ h => h.total.trans (hw i hi))

end KiwiLean.P16a
