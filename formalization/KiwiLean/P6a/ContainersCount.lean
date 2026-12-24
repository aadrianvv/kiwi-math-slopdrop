module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Counting edges at a vertex and outside an induced hypergraph. -/
@[expose] public section
namespace KiwiLean.P6a.Containers
open Finset

variable {V : Type*} [DecidableEq V] {r : ℕ} {ζ : ℝ}

/-- The edges of H contained in A. -/
def induced (H : Finset (Finset V)) (A : Finset V) : Finset (Finset V) :=
  H.filter (· ⊆ A)

/-- A family of edges has no edge contained in I. -/
def Independent (H : Finset (Finset V)) (I : Finset V) : Prop :=
  ∀ e ∈ H, ¬ e ⊆ I

def star (H : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  H.filter (v ∈ ·)

/-- The link at v after restricting all edges to A. -/
def link (H : Finset (Finset V)) (A : Finset V) (v : V) : Finset (Finset V) :=
  (star (induced H A) v).image (fun e => e.erase v)

variable {H : Finset (Finset V)} {A B I : Finset V} {v : V}

lemma erase_card (H : Finset (Finset V)) (v : V) :
    ((star H v).image (fun e => e.erase v)).card = (star H v).card := by
  apply card_image_iff.mpr
  intro e he f hf h
  have he' : v ∈ e := (mem_filter.mp he).2
  have hf' : v ∈ f := (mem_filter.mp hf).2
  exact (insert_erase he').symm.trans ((congrArg (insert v) h).trans (insert_erase hf'))

lemma link_uniform (h : ∀ e ∈ H, e.card = r + 1) (A : Finset V) (v : V) :
    ∀ e ∈ link H A v, e.card = r := by
  intro e he
  obtain ⟨f, hf, rfl⟩ := mem_image.mp he
  obtain ⟨ha, hv⟩ := mem_filter.mp hf
  rw [card_erase_of_mem hv, h f (mem_filter.mp ha).1, Nat.add_sub_cancel]

lemma link_subset (H : Finset (Finset V)) (A : Finset V) (v : V) :
    ∀ e ∈ link H A v, e ⊆ A := by
  intro e he
  obtain ⟨f, hf, rfl⟩ := mem_image.mp he
  exact (erase_subset v f).trans (mem_filter.mp (mem_filter.mp hf).1).2

lemma independent_link (h : Independent H I) (hv : v ∈ I) (A : Finset V) :
    Independent (link H A v) I := by
  intro e he hs
  obtain ⟨f, hf, rfl⟩ := mem_image.mp he
  obtain ⟨ha, hvf⟩ := mem_filter.mp hf
  exact h f (mem_filter.mp ha).1 ((insert_erase hvf) ▸ (insert_subset_iff.mpr ⟨hv, hs⟩))

variable [Fintype V]

/-- At most M^r edges of size r+1 can contain a given vertex. -/
lemma star_bound (h : ∀ e ∈ H, e.card = r + 1) (v : V) :
    (star H v).card ≤ Fintype.card V ^ r := by
  have hs : (star H v).image (fun e => e.erase v) ⊆ powersetCard r univ := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    obtain ⟨hH, hv⟩ := mem_filter.mp hf
    exact mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_erase_of_mem hv, h f hH, Nat.add_sub_cancel]⟩
  have hcard := card_le_card hs
  rw [erase_card, card_powersetCard, card_univ] at hcard
  exact hcard.trans (Nat.choose_le_pow _ _)

/-- Edges lost when passing from A to B can be charged to deleted vertices. -/
lemma edges_lost (h : ∀ e ∈ H, e.card = r + 1) (ha : ∀ e ∈ H, e ⊆ A) (B : Finset V) :
    H.card ≤ (induced H B).card + (A \ B).card * Fintype.card V ^ r := by
  have hs : H ⊆ induced H B ∪ (A \ B).biUnion (star H) := by
    intro e he
    by_cases hB : e ⊆ B
    · exact mem_union_left _ (mem_filter.mpr ⟨he, hB⟩)
    obtain ⟨v, hv, hvB⟩ := not_subset.mp hB
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨v, mem_sdiff.mpr ⟨ha e he hv, hvB⟩, mem_filter.mpr ⟨he, hv⟩⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le_card_mul _ _ _ (fun v _ => star_bound h v)) _))

/-- The terminal container at a node consists of all low-degree vertices. -/
noncomputable def low (H : Finset (Finset V)) (A : Finset V) (r : ℕ) (ζ : ℝ) :=
  A.filter fun v => ((link H A v).card : ℝ) ≤ ζ * (Fintype.card V : ℝ)^r

lemma low_sparse (h : ∀ e ∈ H, e.card = r + 1) (A : Finset V) (hζ : 0 < ζ) :
    ((induced H (low H A r ζ)).card : ℝ) ≤ ζ * (Fintype.card V : ℝ)^(r+1) := by
  let L := low H A r ζ
  have hs : induced H L ⊆ L.biUnion (star (induced H A)) := by
    intro e he
    obtain ⟨he, heL⟩ := mem_filter.mp he
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < e.card by rw [h _ he]; omega)
    have heA : e ⊆ A := heL.trans (filter_subset _ A)
    exact mem_biUnion.mpr ⟨v, heL hv, mem_filter.mpr ⟨mem_filter.mpr ⟨he, heA⟩, hv⟩⟩
  have hv (v : V) (hv : v ∈ L) :
      ((star (induced H A) v).card : ℝ) ≤ ζ * (Fintype.card V : ℝ)^r := by
    rw [← erase_card]
    exact (mem_filter.mp hv).2
  calc
    _ ≤ ((∑ v ∈ L, (star (induced H A) v).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)
    _ ≤ (L.card : ℝ) * (ζ * (Fintype.card V : ℝ)^r) := by
      rw [Nat.cast_sum, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ hv
    _ ≤ (Fintype.card V : ℝ) * (ζ * (Fintype.card V : ℝ)^r) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ L)) (by positivity)
    _ = _ := by ring

/-- At a high-degree vertex, a sparse container for the link removes
at least ζM/2 vertices from the current set A. -/
lemma shrink (h : ∀ e ∈ H, e.card = r + 2)
    (hv : ζ * (Fintype.card V : ℝ)^(r+1) < (link H A v).card) (hB : B ⊆ A)
    (hs : ((induced (link H A v) B).card : ℝ) ≤ ζ / 2 * (Fintype.card V : ℝ)^(r+1)) :
    (B.card : ℝ) + ζ / 2 * Fintype.card V ≤ A.card := by
  have hM : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v⟩)
  have he : ((link H A v).card : ℝ) ≤ (induced (link H A v) B).card +
      (A \ B).card * (Fintype.card V : ℝ)^r := by
    exact_mod_cast edges_lost (link_uniform h A v) (link_subset H A v) B
  have hl : ζ / 2 * Fintype.card V ≤ ((A \ B).card : ℝ) := by
    apply (mul_le_mul_iff_left₀ (show 0 < (Fintype.card V : ℝ)^r by positivity)).mp
    rw [pow_succ] at hs hv
    linarith only [hs, hv, he]
  have hc : ((A \ B).card : ℝ) + B.card = A.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hB
  linarith only [hl, hc]

end KiwiLean.P6a.Containers
