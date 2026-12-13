module

public import KiwiLean.P16a.DenseRectangle
public import Mathlib.Data.Nat.Choose.Basic

/-! Asymmetric rectangle bound for the transition range. Sampling an
s-element set without replacement incurs a loss in the average degree
before taking the s-th power. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Rectangle
open scoped BigOperators Classical

private lemma choose_bound {d N s : ℕ} (hN : 0 < N) (hs : s ≤ N) :
    (((d-s:ℕ):ℝ)/N)^s ≤ (d.choose s:ℝ)/(N.choose s) := by
  rw [div_pow,div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos hs))]
  suffices (d-s)^s * N.choose s ≤ d.choose s * N^s by exact_mod_cast this
  apply Nat.le_of_mul_le_mul_left _ s.factorial_pos
  calc
    _ = (d-s)^s * N.descFactorial s := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      ring
    _ ≤ d.descFactorial s * N^s := Nat.mul_le_mul
      ((Nat.pow_le_pow_left (by omega : d-s ≤ d+1-s) s).trans (Nat.pow_sub_le_descFactorial d s))
      (Nat.descFactorial_le_pow N s)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose,mul_assoc]

private lemma subset_chance {X Y : Finset ℕ} {s : ℕ} (hX : X.Nonempty)
    (hs : s ≤ X.card) (hY : Y ⊆ X) :
    (((Y.card-s:ℕ):ℝ)/X.card)^s ≤ 𝔼 T ∈ X.powersetCard s, if T ⊆ Y then (1:ℝ) else 0 := by
  have he : (X.powersetCard s).filter (fun T => T ⊆ Y) = Y.powersetCard s := by
    ext T
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hY,h.2⟩,h.1⟩⟩
  rw [expect_eq_sum_div_card,sum_boole,he,card_powersetCard,card_powersetCard]
  exact choose_bound (card_pos.mpr hX) hs

/-- Select s distinct rows and then k of their common neighbors. The
density need only be large on the scale of the expected row count. -/
theorem transition_rectangle {s k : ℕ} {S : Fin 2 → Finset ℕ}
    {E : Finset (Fin 2 → ℕ)} {δ : ℝ} (hS : ∀ i, (S i).Nonempty)
    (hE : E ⊆ Fintype.piFinset S) (hδ : 0 < δ)
    (hd : δ ≤ (E.card:ℝ)/(∏ i, ((S i).card:ℝ)))
    (h₀ : 4*(s:ℝ)^2 ≤ δ * (S 0).card)
    (h₁ : (k:ℝ) ≤ (δ/2)^s * (S 1).card) :
    ∃ T : Fin 2 → Finset ℕ, (T 0).card = s ∧ (T 1).card = k ∧ Fintype.piFinset T ⊆ E := by
  have hN (i) : 0 < ((S i).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hS i))
  have hs : (s:ℝ) ≤ δ / 2 * (S 0).card := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · simp only [Nat.cast_zero]
      exact mul_nonneg (by positivity) (hN 0).le
    · have hp : (1:ℝ) ≤ s := by exact_mod_cast h
      nlinarith
  rw [rectangle_density hE] at hd
  have hd' : δ ≤ 1 := by
    refine hd.trans (expect_le (hS 1) fun _ _ => expect_le (hS 0) fun _ _ => ?_)
    split <;> norm_num
  have hs' : s ≤ (S 0).card := by
    exact_mod_cast hs.trans (mul_le_of_le_one_left (hN 0).le (by linarith))
  let Y (y : ℕ) := (S 0).filter fun x => point x y ∈ E
  let g (y : ℕ) := (((Y y).card-s:ℕ):ℝ)/(S 0).card
  have hg (y) : 0 ≤ g y := by unfold g; positivity
  have hmean : δ/2 ≤ 𝔼 y ∈ S 1, g y := by
    have hu (y : ℕ) :
        (𝔼 x ∈ S 0, if point x y ∈ E then (1:ℝ) else 0) ≤ g y + δ/2 := by
      rw [expect_eq_sum_div_card,sum_boole]
      change ((Y y).card:ℝ)/(S 0).card ≤ _
      unfold g
      rw [div_le_iff₀ (hN 0),add_mul,div_mul_cancel₀ _ (hN 0).ne']
      have h : ((Y y).card:ℝ) ≤ (((Y y).card-s:ℕ):ℝ)+s := by
        exact_mod_cast (show (Y y).card ≤ (Y y).card-s+s by omega)
      linarith only [h,hs]
    have hh := hd.trans (expect_le_expect (fun y _ => hu y))
    rw [expect_add_distrib,expect_const (hS 1)] at hh
    linarith only [hh]
  let X := (S 0).powersetCard s
  have hx : X.Nonempty := by
    unfold X
    rw [← card_pos,card_powersetCard]
    exact Nat.choose_pos hs'
  have he : (k:ℝ)/(S 1).card ≤
      𝔼 T ∈ X, 𝔼 y ∈ S 1, if T ⊆ Y y then (1:ℝ) else 0 := by
    rw [expect_comm]
    refine ((div_le_iff₀ (hN 1)).mpr h₁).trans
      ((pow_le_pow_left₀ (by positivity) hmean s).trans ?_)
    refine (QuantileBox.jensen (hS 1) (fun y _ => hg y) s).trans ?_
    exact expect_le_expect fun y _ => subset_chance (hS 0) hs' (filter_subset _ _)
  obtain ⟨A,hA,hk⟩ := exists_le_of_le_expect hx he
  rw [expect_eq_sum_div_card,sum_boole,div_le_div_iff_of_pos_right (hN 1),Nat.cast_le] at hk
  obtain ⟨B,hB,hk⟩ := exists_subset_card_eq hk
  let T : Fin 2 → Finset ℕ := Fin.cons A (fun _ : Fin 1 => B)
  refine ⟨T,(mem_powersetCard.mp hA).2,hk,?_⟩
  intro v hv
  have h₀' : v 0 ∈ A := Fintype.mem_piFinset.mp hv 0
  have h₁' : v 1 ∈ B := Fintype.mem_piFinset.mp hv 1
  have hm := (mem_filter.mp ((mem_filter.mp (hB h₁')).2 h₀')).2
  rwa [point_eta] at hm

end KiwiLean.P16a
