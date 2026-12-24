module

public import KiwiLean.P16a.BicycleGrowth

/-! Breadth-first exploration from an initial family of edges and vertices.
We retain the initial edge and vertex counts separately because the initial
family can itself have excess. -/

@[expose] public section
namespace KiwiLean.P16a.Bicycle
open Finset

variable {E V : Type} [DecidableEq E] [DecidableEq V] (a b : E → V)

/-- Every target set can be joined back to the initial vertices using at
most k edges per target, in addition to the initial edges. Attaching paths
does not increase the difference between vertex and edge counts. -/
structure Forest (H P₀ : Finset E) (S₀ : Finset V) (k : ℕ)
    (S : Finset V) (P : Finset E) : Prop where
  edges : P ⊆ H
  verts : vertices a b P ⊆ S
  roots : S₀ ⊆ S
  count : P.card + S₀.card ≤ S.card + P₀.card
  paths : ∀ T ⊆ S, ∃ Q ⊆ P, P₀ ⊆ Q ∧ Q.card ≤ P₀.card + k*T.card ∧
    (vertices a b Q ∪ T).card + P₀.card ≤ Q.card + S₀.card

variable {a b} {H P₀ P : Finset E} {S₀ S : Finset V} {k : ℕ}

omit [DecidableEq E] in
theorem Forest.start (hp : P₀ ⊆ H) (hv : vertices a b P₀ ⊆ S₀) :
    Forest a b H P₀ S₀ 0 S₀ P₀ where
  edges := hp
  verts := hv
  roots := Subset.rfl
  count := by omega
  paths T ht := by
    refine ⟨P₀,Subset.rfl,Subset.rfl,by simp,?_⟩
    have := card_le_card (union_subset hv ht)
    omega

omit [DecidableEq E] in
/-- A new vertex can be attached by a single edge to an old one. -/
private theorem forest_parents (x : V) (hx : x ∈ (S ∪ vertices a b (incident a b H S)) \ S) :
    ∃ e ∈ H, ∃ y ∈ S, (a e = x ∨ b e = x) ∧
      ∀ z, a e = z ∨ b e = z → z = x ∨ z = y := by
  obtain ⟨hx,hnot⟩ := mem_sdiff.mp hx
  obtain ⟨e,he,h⟩ := (mem_vertices a b).mp ((mem_union.mp hx).resolve_left hnot)
  obtain ⟨he,h'⟩ := mem_filter.mp he
  rcases h with rfl | rfl
  · exact ⟨e,he,b e,h'.resolve_left hnot,Or.inl rfl,fun _ hz => hz.imp Eq.symm Eq.symm⟩
  · exact ⟨e,he,a e,h'.resolve_right hnot,Or.inr rfl,fun _ hz => hz.symm.imp Eq.symm Eq.symm⟩

/-- Add one breadth-first layer and assign one parent edge per fresh vertex. -/
theorem Forest.step (tr : Forest a b H P₀ S₀ k S P) (hH : H.Nonempty) :
    ∃ P', Forest a b H P₀ S₀ (k+1) (S ∪ vertices a b (incident a b H S)) P' := by
  obtain ⟨e₀,_⟩ := hH
  let : Nonempty E := ⟨e₀⟩
  let : Nonempty V := ⟨a e₀⟩
  let S' := S ∪ vertices a b (incident a b H S)
  let W := S' \ S
  have hsub : S ⊆ S' := subset_union_left
  have par (x : V) (hx : x ∈ W) :
      ∃ e y, e ∈ H ∧ y ∈ S ∧ (a e = x ∨ b e = x) ∧
        ∀ z, a e = z ∨ b e = z → z = x ∨ z = y := by
    obtain ⟨e,he,y,hy,h⟩ := forest_parents x hx
    exact ⟨e,y,he,hy,h⟩
  choose! p f hp hf ha hb using par
  have inj : Set.InjOn p W := by
    intro x hx y hy he
    rcases hb x hx y (he.symm ▸ ha y hy) with h | h
    · exact h.symm
    · exact ((mem_sdiff.mp hy).2 (h.symm ▸ hf x hx)).elim
  refine ⟨P ∪ W.image p, union_subset tr.edges ?_, ?_, tr.roots.trans hsub, ?_, ?_⟩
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
  · change (P ∪ W.image p).card + S₀.card ≤ S'.card + P₀.card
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
    obtain ⟨Q,hq,hq₀,hqc,hqv⟩ := tr.paths U hu
    have hdis : Disjoint Q (R.image p) := by
      apply disjoint_left.mpr
      intro e he h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (mem_sdiff.mp hx).2 (tr.verts ((mem_vertices a b).mpr ⟨p x,hq he,ha x (hr hx)⟩))
    have hc : (Q ∪ R.image p).card = Q.card + R.card := by
      rw [card_union_of_disjoint hdis, card_image_of_injOn (inj.mono (show (R : Set V) ⊆ W from hr))]
    refine ⟨Q ∪ R.image p, union_subset_union hq (image_subset_image hr),
      hq₀.trans subset_union_left, ?_, ?_⟩
    · rw [hc, Nat.succ_mul, ← add_assoc]
      exact Nat.add_le_add (hqc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left k huc) _)) (card_le_card sdiff_subset)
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
    have := (card_le_card hvs).trans (card_union_le _ _)
    omega

end KiwiLean.P16a.Bicycle
