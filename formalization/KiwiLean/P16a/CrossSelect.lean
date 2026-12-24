module

public import KiwiLean.P16a.TiltedSelect

/-! Selection on a short interval whose location can be much larger than its length. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Real

/-- At the crossover, the length of the interval controls the uniform loss.
The center for the weighted estimate may depend on the first coordinate. -/
theorem cross_select {ι : Type} {L D : ℝ} (hd : 10^8 ≤ D)
    (μ : ℕ → ℝ) (E : Finset ι) (R A B : ι → ℕ) (he : E.Nonempty)
    (h : ∀ i ∈ E, R i ≤ 20 ∧ L/3 - 1.25*D ≤ (A i:ℝ) ∧ (A i:ℝ) ≤ L/3 + 0.8*D + 1 ∧
      L/3 - 1.25*D ≤ (B i:ℝ) ∧ (B i:ℝ) ≤ L/3 + 0.8*D + 1) :
    ∃ (r a b : ℕ) (F : Finset ι), F ⊆ E ∧
      (∀ i ∈ F, R i = r ∧ A i = a ∧ B i = b) ∧
      (E.card:ℝ)*exp (-D/10) ≤ F.card ∧
      (E.card:ℝ)*exp (-(r:ℝ) - (|(a:ℝ)-μ r|+|(b:ℝ)-μ r|)/200 - 40) ≤ F.card := by
  let l := L/3 - 1.25*D
  let u := L/3 + 0.8*D + 1
  let I := Icc ⌈l⌉₊ ⌊u⌋₊
  let S := range 21 ∪ I
  have hm (j : ℕ) (hl : l ≤ j) (hu : (j:ℝ) ≤ u) : j ∈ I :=
    mem_Icc.mpr ⟨Nat.ceil_le.mpr hl,Nat.le_floor hu⟩
  have hk (i : ι) (hi : i ∈ E) : R i ∈ S ∧ A i ∈ S ∧ B i ∈ S := by
    obtain ⟨hr,ha,ha',hb,hb'⟩ := h i hi
    exact ⟨mem_union_left _ (mem_range.mpr (by omega)),mem_union_right _ (hm _ ha ha'),
      mem_union_right _ (hm _ hb hb')⟩
  have hi : (I.card:ℝ) ≤ 3*D := by
    obtain ⟨i,hi⟩ := he
    obtain ⟨_,ha,ha',_⟩ := h i hi
    have hu : 0 ≤ u := (Nat.cast_nonneg _).trans ha'
    have hle : ⌈l⌉₊ ≤ ⌊u⌋₊ + 1 := Nat.le_succ_of_le
      ((Nat.ceil_le.mpr ha).trans (Nat.le_floor ha'))
    rw [show I = Icc ⌈l⌉₊ ⌊u⌋₊ from rfl, Nat.card_Icc, Nat.cast_sub hle,Nat.cast_add,Nat.cast_one]
    have hlen : u-l+1 ≤ 3*D := by unfold l u; linarith only [hd]
    linarith only [Nat.le_ceil l,Nat.floor_le hu,hlen]
  have hc : (S.card:ℝ) ≤ 2*(2*D) := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr (card_union_le (range 21) I)
    rw [card_range,Nat.cast_add] at hh
    rw [show (↑(21 : ℕ) : ℝ) = 21 by norm_num] at hh
    exact hh.trans (by linarith only [hi,hd])
  obtain ⟨r,a,b,F,hF,hkey,hw,hμ⟩ := Tilted.select_finite (by linarith only [hd] : 16 ≤ 2*D)
    S hc μ E R A B he hk
  refine ⟨r,a,b,F,hF,hkey,le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
    (Nat.cast_nonneg _)) hw,hμ⟩
  have hd' : 0 < D/80 := by linarith
  rw [show 2*D = 160*(D/80) by ring,log_mul (by norm_num) hd'.ne']
  linarith only [log_le_sub_one_of_pos hd',log_le_sub_one_of_pos (by norm_num : (0:ℝ)<160),hd]

end KiwiLean.P16a
