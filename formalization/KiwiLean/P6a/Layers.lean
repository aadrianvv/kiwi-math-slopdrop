module

public import KiwiLean.P6a.Realizes
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sigma

/-! Successive antichain layers. The rank intervals of different layers
are disjoint, and the permutations inside each layer are independent. -/

@[expose] public section
namespace KiwiLean.P6a
open Finset
noncomputable section

namespace Layers
variable {I : Type} [LinearOrder I] (m : I → ℕ)

private abbrev Vertex := Σ i, Fin (m i)

@[instance_reducible] private def layerOrder : PartialOrder (Vertex m) where
  le x y := x = y ∨ x.1 < y.1
  lt x y := x.1 < y.1
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro a b c (rfl | hab) hbc
    · exact hbc
    rcases hbc with rfl | hbc
    · exact Or.inr hab
    exact Or.inr (hab.trans hbc)
  le_antisymm := by
    rintro a b (rfl | hab) (hba | hba)
    · rfl
    · rfl
    · exact hba.symm
    · exact (hab.not_ge hba.le).elim
  lt_iff_le_not_ge := by
    intro x y
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | hyx)
      · exact lt_irrefl _ h
      · exact h.not_ge hyx.le
    · rintro ⟨rfl | h, hn⟩
      · exact (hn (Or.inl rfl)).elim
      exact h

attribute [local instance] layerOrder
variable [Fintype I]

omit [LinearOrder I] in
private lemma size : Fintype.card (Vertex m) = ∑ i, m i := by
  simp [Vertex, Fintype.card_sigma]

private def offset (i : I) := ∑ j : I with j < i, m j

private lemma offset_le {i : I} (S : Finset I) (h : ∀ j ≤ i, j ∈ S) :
    offset m i + m i ≤ ∑ j ∈ S, m j := by
  have he : i ∉ (univ.filter fun j => j < i) := by simp
  rw [offset, Nat.add_comm, ← sum_insert he]
  apply sum_le_sum_of_subset
  intro j hj
  rcases mem_insert.mp hj with rfl | hj
  · exact h j le_rfl
  exact h j (mem_filter.mp hj).2.le

private lemma separated {i j : I} (h : i < j) : offset m i + m i ≤ offset m j :=
  offset_le m _ fun _ ha => mem_filter.mpr ⟨mem_univ _,ha.trans_lt h⟩

private abbrev Perms := (i : I) → Equiv.Perm (Fin (m i))

private def rank (σ : Perms m) (x : Vertex m) : ℕ :=
  offset m x.1 + (σ x.1 x.2).val

private lemma rank_lt (σ : Perms m) {x y : Vertex m} (h : x.1 < y.1) :
    rank m σ x < rank m σ y :=
  (Nat.add_lt_add_left (σ x.1 x.2).isLt _).trans_le
    ((separated m h).trans (Nat.le_add_right _ _))

private lemma rank_injective (σ : Perms m) : Function.Injective (rank m σ) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (ne_of_lt (rank_lt m σ (x := ⟨i,x⟩) (y := ⟨j,y⟩) hij) he).elim
  · have hxy : x = y := (σ i).injective (Fin.ext (Nat.add_left_cancel he))
    rw [hxy]
  · exact (ne_of_lt (rank_lt m σ (x := ⟨j,y⟩) (y := ⟨i,x⟩) hij) he.symm).elim

private lemma many_extensions : (∏ i, (m i).factorial) ≤ extensions (Vertex m) := by
  classical
  have hc : (univ : Finset (Perms m)).card = ∏ i, (m i).factorial := by
    rw [card_univ, Fintype.card_pi]
    simp [Fintype.card_perm]
  rw [← hc, extensions]
  refine card_le_card_of_injOn (rank m) ?_ ?_
  · intro σ _
    refine mem_filter.mpr ⟨mem_orders.mpr ⟨?_, ?_⟩, rank_injective m σ⟩
    · intro x y h
      rcases h with rfl | h
      · exact le_rfl
      exact (rank_lt m σ h).le
    · intro x
      have hb := offset_le m (i := x.1) univ (fun _ _ => mem_univ _)
      rw [size]
      unfold rank
      have := (σ x.1 x.2).isLt
      omega
  · intro σ _ τ _ he
    funext i
    apply Equiv.ext
    intro j
    exact Fin.ext (Nat.add_left_cancel (congrFun he ⟨i,j⟩))

private lemma pair_count :
    2 * comparisons (Vertex m) + (∑ i, (m i)^2) = (∑ i, m i)^2 := by
  classical
  let lt (x y : Vertex m) := if x.1 < y.1 then 1 else 0
  let eq (x y : Vertex m) := if x.1 = y.1 then 1 else 0
  have he (x y : Vertex m) : lt x y + lt y x + eq x y = 1 := by
    rcases lt_trichotomy x.1 y.1 with h | h | h
    · simp [lt,eq,h,h.not_gt,h.ne]
    · simp [lt,eq,h]
    · simp [lt,eq,h,h.not_gt,h.ne']
  have hc : comparisons (Vertex m) = ∑ x, ∑ y, lt x y := by
    rw [comparisons,card_filter,Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : x < y
    · have h' : x.1 < y.1 := h
      simp [lt,h,h']
    have h' : ¬ x.1 < y.1 := h
    simp [lt,h,h']
  have hd : (∑ x, ∑ y, eq x y) = ∑ i, (m i)^2 := by
    have h (x : Vertex m) : ∑ y, eq x y = m x.1 := by
      rw [Fintype.sum_sigma]
      refine Eq.trans (sum_congr rfl ?_) (Fintype.sum_ite_eq x.1 m)
      intro i _
      by_cases hi : x.1 = i <;> simp [eq,hi]
    simp_rw [h]
    rw [Fintype.sum_sigma]
    simp [sq]
  have hs : (∑ x, ∑ y, (lt x y + lt y x + eq x y)) = (∑ i, m i)^2 := by
    simp only [he, sum_const, card_univ, smul_eq_mul, mul_one, size, sq]
  simp only [sum_add_distrib, hd, ← hc] at hs
  rw [sum_comm, ← hc] at hs
  rwa [two_mul]

end Layers

/-- Successive antichain layers of the prescribed sizes yield the stated
number of comparable pairs and at least the product of the layer factorials
many linear extensions. Zero-sized layers are allowed. -/
theorem realizes_layers {I : Type} [Fintype I] [LinearOrder I] (m : I → ℕ)
    {n : ℕ} (hn : ∑ i, m i = n) :
    ∃ c e : ℕ, Realizes n c e ∧ 2*c + (∑ i, (m i)^2) = n^2 ∧
      (∏ i, (m i).factorial) ≤ e := by
  subst n
  let : PartialOrder (Layers.Vertex m) := Layers.layerOrder m
  exact ⟨comparisons (Layers.Vertex m), extensions (Layers.Vertex m),
    ⟨Layers.Vertex m, inferInstance, inferInstance, inferInstance, Layers.size m, rfl, rfl⟩,
    Layers.pair_count m, Layers.many_extensions m⟩

end
end KiwiLean.P6a
