module

public import KiwiLean.P16a.QuantileBox

/-! A complete rectangle from a single application of Jensen. Only
the first coordinate is sampled, so only it incurs a collision cost. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset QuantileBox
open scoped BigOperators Classical
noncomputable section

namespace Rectangle

def point (x y : ℕ) : Fin 2 → ℕ := Fin.cons x (fun _ : Fin 1 => y)

lemma point_eta (v : Fin 2 → ℕ) : point (v 0) (v 1) = v := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨rfl,rfl⟩

lemma rectangle_expect (S : Fin 2 → Finset ℕ) (f : (Fin 2 → ℕ) → ℝ) :
    (𝔼 v ∈ Fintype.piFinset S, f v) =
      𝔼 y ∈ S 1, 𝔼 x ∈ S 0, f (point x y) := by
  rw [expect_comm,← expect_product']
  let e : (Fin 2 → ℕ) ≃ ℕ × ℕ := ⟨fun v => (v 0,v 1),fun p => point p.1 p.2,
    point_eta,fun _ => rfl⟩
  apply expect_equiv e
  · intro v
    rw [Fintype.mem_piFinset,mem_product]
    exact Fin.forall_fin_two
  · intro v _
    exact congrArg f (point_eta v).symm

lemma rectangle_density {S : Fin 2 → Finset ℕ} {E : Finset (Fin 2 → ℕ)}
    (hE : E ⊆ Fintype.piFinset S) :
    (E.card:ℝ)/(∏ i, ((S i).card:ℝ)) =
      𝔼 y ∈ S 1, 𝔼 x ∈ S 0, if point x y ∈ E then (1:ℝ) else 0 := by
  rw [← rectangle_expect S (fun z => if z ∈ E then (1:ℝ) else 0),
    expect_eq_sum_div_card,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hE,
    Fintype.card_piFinset,Nat.cast_prod]

end Rectangle
open Rectangle

/-- If the expected common neighborhood exceeds the desired size plus
the cost of repeated rows, there is a complete rectangle of distinct
entries with exactly the specified dimensions. -/
theorem dense_rectangle {s k : ℕ} {S : Fin 2 → Finset ℕ} {E : Finset (Fin 2 → ℕ)} {δ : ℝ}
    (hS : ∀ i, (S i).Nonempty) (hE : E ⊆ Fintype.piFinset S)
    (hδ : 0 < δ) (hd : δ ≤ (E.card:ℝ)/(∏ i, ((S i).card:ℝ)))
    (h : (s:ℝ)^2 / (S 0).card + k / ((S 1).card:ℝ) < δ^s) :
    ∃ T : Fin 2 → Finset ℕ, (T 0).card = s ∧ (T 1).card = k ∧ Fintype.piFinset T ⊆ E := by
  let f (z : Fin 2 → ℕ) := if z ∈ E then (1:ℝ) else 0
  have hf (z) : 0 ≤ f z := by unfold f; split <;> norm_num
  rw [rectangle_density hE] at hd
  let g (x : Fin s → ℕ) (y : ℕ) := ∏ i, f (point (x i) y)
  have he : δ^s ≤ 𝔼 x ∈ draws s (S 0), 𝔼 y ∈ S 1, g x y := by
    refine (pow_le_pow_left₀ hδ.le hd s).trans ?_
    refine (jensen (hS 1) (fun y _ => expect_nonneg fun x _ => hf (point x y)) s).trans ?_
    rw [expect_comm (draws s (S 0))]
    exact le_of_eq (expect_congr rfl fun y _ => expect_pow _ _ _)
  have hr : (𝔼 x ∈ draws s (S 0), (bad x + k / ((S 1).card:ℝ))) < δ^s := by
    have hne : (draws s (S 0)).Nonempty := Fintype.piFinset_nonempty.mpr fun _ => hS 0
    rw [expect_add_distrib,expect_const hne]
    refine lt_of_le_of_lt (add_le_add ?_ le_rfl) h
    exact (repeat_bound (hS 0) s).trans (div_le_div_of_nonneg_right
      (by nlinarith [Nat.cast_nonneg (α := ℝ) s]) (by positivity))
  obtain ⟨x,_,hx⟩ := exists_lt_of_expect_lt_expect (hr.trans_le he)
  have hi : Function.Injective x := by
    by_contra hn
    have hu : (𝔼 y ∈ S 1, g x y) ≤ 1 := by
      refine expect_le (hS 1) fun y _ => prod_le_one₀ (fun _ _ => hf _) fun _ _ => ?_
      unfold f
      split <;> norm_num
    rw [bad,ite_eq_right hn] at hx
    exact (le_add_of_nonneg_right (by positivity)).not_gt (hx.trans_le hu)
  let Y := (S 1).filter (fun y => ∀ i, point (x i) y ∈ E)
  have hcard : k ≤ Y.card := by
    have hh : (𝔼 y ∈ S 1, g x y) = (Y.card:ℝ)/(S 1).card := by
      unfold g f Y
      simp only [expect_eq_sum_div_card,prod_boole,mem_univ,true_implies,sum_boole]
    rw [bad,ite_eq_left hi,zero_add,hh] at hx
    exact Nat.cast_le.mp ((div_lt_div_iff_of_pos_right
      (Nat.cast_pos.mpr (card_pos.mpr (hS 1)))).mp hx).le
  obtain ⟨B,hB,hk⟩ := exists_subset_card_eq hcard
  let T : Fin 2 → Finset ℕ := Fin.cons (univ.image x) (fun _ : Fin 1 => B)
  refine ⟨T,?_,hk,?_⟩
  · change (univ.image x).card = s
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  · intro v hv
    have h₀ : v 0 ∈ univ.image x := Fintype.mem_piFinset.mp hv 0
    have h₁ : v 1 ∈ B := Fintype.mem_piFinset.mp hv 1
    obtain ⟨i,_,he⟩ := mem_image.mp h₀
    have hm := (mem_filter.mp (hB h₁)).2 i
    rwa [he,point_eta] at hm

/-- A common lower bound for the side lengths gives a rectangle
with more than R entries whenever s is positive. -/
theorem dense_rectangle_size {s R : ℕ} {S : Fin 2 → Finset ℕ}
    {E : Finset (Fin 2 → ℕ)} {δ X : ℝ} (hE : E ⊆ Fintype.piFinset S)
    (hδ : 0 < δ) (hd : δ ≤ (E.card:ℝ)/(∏ i, ((S i).card:ℝ)))
    (hX : 0 < X) (hl : ∀ i, X ≤ (S i).card)
    (h : (s:ℝ)^2 + R + 2 ≤ δ^s * X) :
    ∃ T : Fin 2 → Finset ℕ, (T 0).card = s ∧ (T 1).card = R/s+1 ∧ Fintype.piFinset T ⊆ E := by
  have hS (i) := card_pos.mp (Nat.cast_pos.mp (hX.trans_le (hl i)))
  refine dense_rectangle hS hE hδ hd ?_
  refine lt_of_le_of_lt (add_le_add (div_le_div_of_nonneg_left (by positivity) hX (hl 0))
    (div_le_div_of_nonneg_left (by positivity) hX (hl 1))) ?_
  rw [← add_div,div_lt_iff₀ hX,Nat.cast_add,Nat.cast_one]
  linarith only [h,Nat.cast_le (α := ℝ) |>.mpr (Nat.div_le_self R s)]

end
end KiwiLean.P16a
