module

public import KiwiLean.P16a.UniformDirectScale

/-! Only the two largest entries are binned. This uses at most
`(log n)^2` classes, independently of the length of the tail. -/

@[expose] public section
namespace KiwiLean.P16a.Uniform
open Finset Real Profile

variable {ι : Type} {n : ℕ} {δ θ b : ℝ} {E : Finset ι}

private lemma select_pair (h : Scale n δ) (he : (n:ℝ)^θ ≤ E.card) (f : ι → ℕ × ℕ)
    (hf : ∀ i ∈ E, f i ∈ range (⌈1/δ⌉₊+2) ×ˢ range (⌈1/δ⌉₊+2)) :
    ∃ r ∈ E, (n:ℝ)^(θ-2*δ) ≤ (E.filter fun i => f i = f r).card := by
  let T := E.image f
  have hne := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp ((rpow_pos_of_pos h.pos θ).trans_le he))
  obtain ⟨q,hq,hm⟩ := T.exists_max_image (fun z => (E.filter fun i => f i = z).card)
    (hne.image f)
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
  let A := E.filter fun i => f i = f r
  have hcard : E.card ≤ A.card * T.card :=
    card_le_mul_card_image_of_maps_to (fun i hi => mem_image_of_mem f hi) _ hm
  have ht : (T.card:ℝ) ≤ (n:ℝ)^(2*δ) := by
    have hu := card_le_card (image_subset_iff.mpr hf)
    rw [card_product, card_range, ← sq] at hu
    rw [h.power_two]
    apply le_trans ((Nat.cast_le (α := ℝ)).mpr hu)
    push_cast
    exact pow_le_pow_left₀ (by positivity) h.bins _
  refine ⟨r,hr,(mul_le_mul_iff_left₀ (rpow_pos_of_pos h.pos (2*δ))).mp ?_⟩
  rw [← rpow_add h.pos,sub_add_cancel]
  apply he.trans
  exact ((Nat.cast_le (α := ℝ)).mpr hcard).trans (by
    rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))

/-- The selected exponents X and Y are padded lower endpoints, so
the common upper bounds cost at most one mesh width. -/
theorem select (h : Scale n δ) (he : (n:ℝ)^θ ≤ E.card)
    (hθ : θ ≤ 1) (hb : b ≤ θ-10*δ)
    (x y : ι → ℕ) (hx : ∀ i ∈ E, 1 ≤ x i ∧ weight n (x i) ≤ θ-10*δ)
    (hy : ∀ i ∈ E, 1 ≤ y i ∧ weight n (y i) ≤ weight n (x i)) :
    ∃ (A : Finset ι) (X Y : ℝ), A ⊆ E ∧ (n:ℝ)^(θ-2*δ) ≤ A.card ∧ b ≤ Y ∧
      Y ≤ X ∧ X ≤ θ-10*δ ∧
      (∀ i ∈ A, X ≤ max (weight n (x i)) b ∧ (x i:ℝ) ≤ (n:ℝ)^(X+2*δ)) ∧
      (∀ i ∈ A, Y ≤ max (weight n (y i)) b ∧ (y i:ℝ) ≤ (n:ℝ)^(Y+2*δ)) := by
  let bin (z : ℕ) := ⌊weight n z / δ⌋₊
  let f (i : ι) := (bin (x i),bin (y i))
  let pad (z : ℕ) := max ((bin z:ℝ)*δ) b
  have hd := h.delta
  have hbin (z : ℕ) (hz : weight n z ≤ θ-10*δ) : bin z ∈ range (⌈1/δ⌉₊+2) := by
    have hu := Nat.floor_mono (div_le_div_of_nonneg_right (show weight n z ≤ 1 by linarith) hd.le)
    have ht := hu.trans (Nat.floor_le_ceil _)
    exact mem_range.mpr (by unfold bin; omega)
  obtain ⟨r,hr,hcard⟩ := select_pair h he f fun i hi => mem_product.mpr
    ⟨hbin _ (hx i hi).2,hbin _ ((hy i hi).2.trans (hx i hi).2)⟩
  have hlow (z : ℕ) (hz : 1 ≤ z) : pad z ≤ max (weight n z) b :=
    max_le_max ((le_div_iff₀ hd).mp (Nat.floor_le
      (div_nonneg (weight_nonneg h.base hz) hd.le))) le_rfl
  have hbound {u v : ℕ} (hu : 1 ≤ u) (he : bin u = bin v) :
      pad v ≤ max (weight n u) b ∧ (u:ℝ) ≤ (n:ℝ)^(pad v + 2*δ) := by
    have he' : pad u = pad v := by simp only [pad,he]
    rw [← he']
    refine ⟨hlow u hu,(weight_le_iff h.base hu).mp ?_⟩
    have ht : weight n u < ((bin u:ℝ)+1)*δ :=
      (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
    unfold pad
    linarith only [ht,hd,le_max_left ((bin u:ℝ)*δ) b]
  refine ⟨_,pad (x r),pad (y r),filter_subset _ _,hcard,le_max_right _ _,?_,
    (hlow _ (hx r hr).1).trans (max_le (hx r hr).2 hb),?_,?_⟩
  · have hm : bin (y r) ≤ bin (x r) := Nat.floor_mono
      (div_le_div_of_nonneg_right (hy r hr).2 hd.le)
    exact max_le_max (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hd.le) le_rfl
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact hbound (hx i hi).1 (congrArg Prod.fst he)
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact hbound (hy i hi).1 (congrArg Prod.snd he)

end KiwiLean.P16a.Uniform
