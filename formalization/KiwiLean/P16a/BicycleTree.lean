module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! A breadth-first exploration of a finite labelled multigraph. Each edge has
two endpoints, which may coincide. Different labels may have identical endpoints. -/

@[expose] public section
namespace KiwiLean.P16a.Bicycle
open Finset

variable {E V : Type} [DecidableEq E] [DecidableEq V] (a b : E → V)

/-- The vertices of a set of edge labels. -/
def vertices (A : Finset E) := A.image a ∪ A.image b

omit [DecidableEq E] in
theorem mem_vertices {A : Finset E} {x : V} :
    x ∈ vertices a b A ↔ ∃ e ∈ A, a e = x ∨ b e = x := by
  simp only [vertices, mem_union, mem_image]
  constructor
  · rintro (⟨e,he,rfl⟩|⟨e,he,rfl⟩)
    · exact ⟨e,he,Or.inl rfl⟩
    · exact ⟨e,he,Or.inr rfl⟩
  · rintro ⟨e,he,h|h⟩
    · exact Or.inl ⟨e,he,h⟩
    · exact Or.inr ⟨e,he,h⟩

omit [DecidableEq E] in
theorem vertices_mono {A B : Finset E} (h : A ⊆ B) : vertices a b A ⊆ vertices a b B :=
  union_subset_union (image_subset_image h) (image_subset_image h)

theorem vertices_union (A B : Finset E) :
    vertices a b (A ∪ B) = vertices a b A ∪ vertices a b B := by
  simp only [vertices, image_union]
  ac_rfl

/-- All labels meeting the current set of vertices. -/
def incident (H : Finset E) (S : Finset V) :=
  H.filter fun e => a e ∈ S ∨ b e ∈ S

/-- The selected tree edges `P` connect any target set to the root at a cost
of at most `k` edges per target. The last inequality accounts for the root
even when the target set contains it and the chosen paths are empty. -/
structure Tree (H : Finset E) (k : ℕ) (S : Finset V) (P : Finset E) : Prop where
  edges : P ⊆ H
  verts : vertices a b P ⊆ S
  count : P.card + 1 ≤ S.card
  paths : ∀ T ⊆ S, ∃ Q ⊆ P, Q.card ≤ k * T.card ∧
    (vertices a b Q ∪ T).card ≤ Q.card + 1

variable {a b} {H P : Finset E} {S : Finset V} {k : ℕ}

omit [DecidableEq E] in
theorem Tree.root (H : Finset E) (x : V) : Tree a b H 0 {x} ∅ where
  edges := empty_subset _
  verts := by simp [vertices]
  count := by simp
  paths T ht := by
    refine ⟨∅, Subset.rfl, by simp, ?_⟩
    simpa [vertices] using card_le_card ht

omit [DecidableEq E] in
/-- A new vertex can be attached by a single edge to an old one. -/
private theorem parents (x : V) (hx : x ∈ (S ∪ vertices a b (incident a b H S)) \ S) :
    ∃ e ∈ H, ∃ y ∈ S, (a e = x ∨ b e = x) ∧
      ∀ z, a e = z ∨ b e = z → z = x ∨ z = y := by
  obtain ⟨hx,hnot⟩ := mem_sdiff.mp hx
  obtain ⟨e,he,h⟩ := (mem_vertices a b).mp ((mem_union.mp hx).resolve_left hnot)
  obtain ⟨he,h'⟩ := mem_filter.mp he
  rcases h with rfl | rfl
  · exact ⟨e,he,b e,h'.resolve_left hnot,Or.inl rfl,fun _ hz => hz.imp Eq.symm Eq.symm⟩
  · exact ⟨e,he,a e,h'.resolve_right hnot,Or.inr rfl,fun _ hz => hz.symm.imp Eq.symm Eq.symm⟩

/-- Add one breadth-first layer and assign one parent edge per fresh vertex. -/
theorem Tree.step (tr : Tree a b H k S P) (hH : H.Nonempty) :
    ∃ P', Tree a b H (k+1) (S ∪ vertices a b (incident a b H S)) P' := by
  obtain ⟨e₀,_⟩ := hH
  let : Nonempty E := ⟨e₀⟩
  let : Nonempty V := ⟨a e₀⟩
  let S' := S ∪ vertices a b (incident a b H S)
  let W := S' \ S
  have hsub : S ⊆ S' := subset_union_left
  have par (x : V) (hx : x ∈ W) :
      ∃ e y, e ∈ H ∧ y ∈ S ∧ (a e = x ∨ b e = x) ∧
        ∀ z, a e = z ∨ b e = z → z = x ∨ z = y := by
    obtain ⟨e,he,y,hy,h⟩ := parents x hx
    exact ⟨e,y,he,hy,h⟩
  choose! p f hp hf ha hb using par
  have inj : Set.InjOn p W := by
    intro x hx y hy he
    rcases hb x hx y (he.symm ▸ ha y hy) with h | h
    · exact h.symm
    · exact ((mem_sdiff.mp hy).2 (h.symm ▸ hf x hx)).elim
  refine ⟨P ∪ W.image p, union_subset tr.edges ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact hp x hx
  · rw [vertices_union]
    refine union_subset (tr.verts.trans hsub) ?_
    intro z hz
    obtain ⟨e,he,hz⟩ := (mem_vertices a b).mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    rcases hb x hx z hz with rfl|rfl
    · exact (mem_sdiff.mp hx).1
    · exact hsub (hf x hx)
  · change (P ∪ W.image p).card + 1 ≤ S'.card
    have hc : W.card + S.card = S'.card := card_sdiff_add_card_eq_card hsub
    have him : (W.image p).card ≤ W.card := card_image_le
    have := tr.count
    have := card_union_le P (W.image p)
    omega
  · intro T ht
    let R := T \ S
    let U := (T ∩ S) ∪ R.image f
    have hr : R ⊆ W := sdiff_subset_sdiff_left _ ht
    have hu : U ⊆ S := by
      refine union_subset inter_subset_right ?_
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact hf x (hr hx)
    have huc : U.card ≤ T.card := by
      apply (card_union_le _ _).trans
      rw [add_comm]
      exact (Nat.add_le_add_right card_image_le _).trans_eq (card_sdiff_add_card_inter T S)
    obtain ⟨Q,hq,hqc,hqv⟩ := tr.paths U hu
    have hdis : Disjoint Q (R.image p) := by
      apply disjoint_left.mpr
      intro e he h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (mem_sdiff.mp hx).2 (tr.verts ((mem_vertices a b).mpr ⟨p x,hq he,ha x (hr hx)⟩))
    have hc : (Q ∪ R.image p).card = Q.card + R.card := by
      rw [card_union_of_disjoint hdis, card_image_of_injOn (inj.mono (show (R : Set V) ⊆ W from hr))]
    refine ⟨Q ∪ R.image p, union_subset_union hq (image_subset_image hr), ?_, ?_⟩
    · rw [hc, Nat.succ_mul]
      exact Nat.add_le_add (hqc.trans (Nat.mul_le_mul_left k huc)) (card_le_card sdiff_subset)
    have hvs : vertices a b (Q ∪ R.image p) ∪ T ⊆ (vertices a b Q ∪ U) ∪ R := by
      rw [vertices_union]
      intro z hz
      rcases mem_union.mp hz with h|h
      · rcases mem_union.mp h with h|h
        · exact mem_union_left _ (mem_union_left _ h)
        obtain ⟨e,he,hz⟩ := (mem_vertices a b).mp h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp he
        rcases hb x (hr hx) z hz with rfl | rfl
        · exact mem_union_right _ hx
        · exact mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem f hx)))
      · by_cases hs : z ∈ S
        · exact mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨h,hs⟩)))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨h,hs⟩)
    rw [hc]
    apply (card_le_card hvs).trans
    apply (card_union_le _ _).trans
    omega

end KiwiLean.P16a.Bicycle
