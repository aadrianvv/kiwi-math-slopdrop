import KiwiLean.P5e.TilePair

/-! Transfer a linear number of defects at affine depths to one of
the two spatial addresses. An arbitrary fixed additive depth cost
is permitted. -/
namespace KiwiLean.P5e.Spatial.Tile
open Finset
open scoped Classical
noncomputable section

def fraction (d : ℕ) := 1/(40*(d:ℝ))

theorem fraction_pos {d : ℕ} (hd : 0 < d) : 0 < fraction d := by
  unfold fraction
  positivity

theorem fraction_le {d n m k q : ℕ} (hd : 0 < d) (hn : m+k ≤ n) (hq : n ≤ 20*q) :
    fraction d * ((m+k+d*n:ℕ):ℝ) ≤ q := by
  rw [fraction,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  have he : n ≤ d*n := by simpa using Nat.mul_le_mul_right n hd
  have hh : d*n ≤ d*(20*q) := Nat.mul_le_mul_left d hq
  have hw : m+k+d*n ≤ q*(40*d) := by
    rw [show q*(40*d) = 2*(d*(20*q)) by ring]
    omega
  exact_mod_cast hw

theorem many_of_count {S : Set ℝ} {f : ℝ → ℝ} {δ x : ℝ} {I : Tile} {m k d n : ℕ}
    (hi : I.covers x) (hx : x ∈ S) (hd : 0 < d) (hn : m+k ≤ n)
    (hb : n ≤ 20*((range (m+k+d*n)).filter fun i ↦ (I.branch x i).Bad S f δ).card) :
    I.word x (m+k+d*n) ∈ many S f δ (fraction d) (m+k+d*n) I := by
  rw [many,mem_filter,desc_word,defects_card]
  exact ⟨mem_univ _,⟨x,hx,branch_covers hi _⟩,fraction_le hd hn hb⟩

theorem transfer {S : Set ℝ} {f : ℝ → ℝ} {δ x : ℝ} {I J : Tile} {m k d n : ℕ}
    {A : Finset ℕ} (hi : I.covers x) (hj : J.covers x) (hx : x ∈ S)
    (hd : 0 < d) (hn : m+k ≤ n) (ha : A ⊆ range n) (hc : n ≤ 10*A.card)
    (hb : ∀ j ∈ A, (I.branch x (m+d*j)).Bad S f δ ∨ (J.branch x (m+d*j)).Bad S f δ) :
    I.word x (m+k+d*n) ∈ many S f δ (fraction d) (m+k+d*n) I ∨
    J.word x (m+k+d*n) ∈ many S f δ (fraction d) (m+k+d*n) J := by
  let B := fun T : Tile ↦ (range (m+k+d*n)).filter fun i ↦ (T.branch x i).Bad S f δ
  let g := fun j : ℕ ↦ m+d*j
  have hinj : Function.Injective g := fun i j h ↦
    Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
  have hsub : A.image g ⊆ B I ∪ B J := by
    intro i hi'
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hi'
    have hm : g j ∈ range (m+k+d*n) := by
      have hh := Nat.mul_lt_mul_of_pos_left (mem_range.mp (ha hj')) hd
      unfold g
      exact mem_range.mpr (by omega)
    rw [mem_union]
    exact (hb j hj').imp (fun h ↦ mem_filter.mpr ⟨hm,h⟩) (fun h ↦ mem_filter.mpr ⟨hm,h⟩)
  have he := (card_le_card hsub).trans (card_union_le (B I) (B J))
  rw [card_image_of_injective _ hinj] at he
  have h : n ≤ 20*(B I).card ∨ n ≤ 20*(B J).card := by omega
  exact h.imp (many_of_count hi hx hd hn) (many_of_count hj hx hd hn)

#print axioms transfer
end
end KiwiLean.P5e.Spatial.Tile