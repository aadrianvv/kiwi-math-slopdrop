module

public import KiwiLean.P16a.CriticalThinBounds

/-! Pigeonhole the two largest positions by their rounded logarithms. -/

@[expose] public section
namespace KiwiLean.P16a.CriticalThin
open Finset Real

variable {ι : Type} {L J U b ℓ : ℝ} {E : Finset ι}
    {P T : ι → Finset ℕ} {x y : ι → ℕ}

private lemma common_bin (h : Scale L J U b ℓ) (he : exp (L-U)/8 ≤ E.card) (f : ι → ℕ × ℕ)
    (hf : ∀ i ∈ E, f i ∈ range ⌊L⌋₊ ×ˢ range ⌊L⌋₊) :
    ∃ r ∈ E, exp (L-U-6*J) ≤ (E.filter fun i => f i = f r).card := by
  let B := E.image f
  have hne := card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (lt_of_lt_of_le (by positivity) he))
  obtain ⟨q,hq,hm⟩ := B.exists_max_image (fun z => (E.filter fun i => f i = z).card)
    (hne.image f)
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
  let A := E.filter fun i => f i = f r
  have hcard : E.card ≤ A.card * B.card :=
    card_le_mul_card_image_of_maps_to (fun i hi => mem_image_of_mem f hi) _ hm
  have hu : (B.card:ℝ) ≤ L*L := by
    have ht := card_le_card (image_subset_iff.mpr hf)
    rw [card_product,card_range] at ht
    apply le_trans ((Nat.cast_le (α := ℝ)).mpr ht)
    rw [Nat.cast_mul]
    exact mul_self_le_mul_self (Nat.cast_nonneg _) (Nat.floor_le h.pos.le)
  have hc : 8*(B.card:ℝ) ≤ exp (6*J) := by
    have h₁ : 8 ≤ exp J := by rw [h.ep]; linarith only [h.large]
    rw [← h.ep] at hu
    refine (mul_le_mul h₁ hu (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [h.j]
  refine ⟨r,hr,(mul_le_mul_iff_left₀ (exp_pos (6*J))).mp ?_⟩
  rw [← exp_add,sub_add_cancel]
  have h₁ := (div_le_iff₀ (by norm_num : (0:ℝ)<8)).mp he
  have h₂ := (Nat.cast_le (α := ℝ)).mpr hcard
  rw [Nat.cast_mul] at h₂
  change _ ≤ (A.card:ℝ)*_
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) A.card)]

private lemma endpoint {x : ι → ℕ} {X : ℝ}
    (hx : ∀ i ∈ E, 1 ≤ x i ∧ (bin (x i):ℝ) = X) :
    (E.image x).card ≤ ⌊exp X⌋₊ := by
  have hs : E.image x ⊆ Icc 1 ⌊exp X⌋₊ := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,rfl⟩ := hx i hi
    exact mem_Icc.mpr ⟨hp,Nat.le_floor (bin_value hp)⟩
  simpa [Nat.card_Icc] using card_le_card hs

lemma select (h : Scale L J U b ℓ) (he : exp (L-U)/8 ≤ E.card)
    (ht : ∀ i ∈ E, Pieces L (P i) (x i) (y i) (T i)) :
    ∃ (A : Finset ι) (X Y : ℝ), A ⊆ E ∧ exp (L-U-6*J) ≤ A.card ∧
      0 ≤ Y ∧ Y ≤ X ∧ X ≤ L/2+1 ∧
      (A.image x).card ≤ ⌊exp X⌋₊ ∧ (A.image y).card ≤ ⌊exp Y⌋₊ ∧
      0 ≤ budget L J U b ℓ X Y ∧
      ∀ i ∈ A, ∑ z ∈ T i, cost b z ≤ budget L J U b ℓ X Y := by
  let f (i : ι) := (bin (x i),bin (y i))
  have hf (i) (hi : i ∈ E) : f i ∈ range ⌊L⌋₊ ×ˢ range ⌊L⌋₊ := by
    have t := ht i hi
    have hs : bin (x i) < ⌊L⌋₊ := by
      have hu : ((bin (x i) + 1:ℕ):ℝ) ≤ L := by
        push_cast
        linarith only [bin_upper t.xpos,t.xl,h.large]
      exact Nat.le_floor hu
    exact mem_product.mpr ⟨mem_range.mpr hs,mem_range.mpr (t.bin_le.trans_lt hs)⟩
  obtain ⟨r,hr,hcard⟩ := common_bin h he f hf
  let A := E.filter fun i => f i = f r
  have t := ht r hr
  refine ⟨A,bin (x r),bin (y r),filter_subset _ _,hcard,Nat.cast_nonneg _,Nat.cast_le.mpr t.bin_le,
    by linarith only [bin_upper t.xpos,t.xl],endpoint ?_,endpoint ?_,?_,?_⟩
  · intro i hi
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    exact ⟨(ht i hi).xpos,congrArg Nat.cast (congrArg Prod.fst hf)⟩
  · intro i hi
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    exact ⟨(ht i hi).ypos,congrArg Nat.cast (congrArg Prod.snd hf)⟩
  · exact (sum_nonneg (fun _ _ => le_max_right _ _)).trans (t.allowance h)
  · intro i hi
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    have hx : bin (x i) = bin (x r) := congrArg Prod.fst hf
    have hy : bin (y i) = bin (y r) := congrArg Prod.snd hf
    rw [← hx,← hy]
    exact (ht i hi).allowance h

end KiwiLean.P16a.CriticalThin
