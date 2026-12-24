import KiwiLean.R552.BlockSides

/-!
# Reassigning bad vertices cannot remove most incompatible incidences

A deficient side charges its entire deficiency at every vertex of
the opposite side. With at most d/2 movable vertices this pays for
restoring all class sizes at the minimum-edit partition.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High
open Rounding

variable {q d : ℕ} {G : SimpleGraph (Vert q d)} [DecidableRel G.Adj]
    {L : Vert q d → Colour q} {B : Finset (Vert q d)}

def assigned (L : Vert q d → Colour q) (c : Colour q) :=
  population (some ∘ L) c

@[simp] lemma mem_assigned {a : Vert q d} {c : Colour q} :
    a ∈ assigned L c ↔ L a = c := by simp [assigned,population]

lemma assigned_large (hb : 2*B.card ≤ d) (hl : ∀ a ∉ B, L a = side a)
    (c : Colour q) : d ≤ 2*(assigned L c).card := by
  have he : part d c ⊆ B ∪ assigned L c := by
    intro a ha
    by_cases h : a ∈ B
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_assigned.mpr ((hl a h).trans (mem_part.mp ha)))
  have ht := (card_le_card he).trans (card_union_le _ _)
  rw [size_part] at ht
  omega

lemma local_missing (hr : G.IsRegularOfDegree d) {a : Vert q d} {c : Colour q}
    (he : bar (L a) = c) : d - (assigned L c).card ≤ (incompatible G L a).card := by
  have hc : G.neighborFinset a ⊆ incompatible G L a ∪ assigned L c := by
    intro b hb
    by_cases h : bar (L a) = L b
    · exact mem_union_right _ (mem_assigned.mpr (h.symm.trans he))
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,h⟩)
  have ht := (card_le_card hc).trans (card_union_le _ _)
  rw [G.card_neighborFinset_eq_degree,hr.degree_eq] at ht
  omega

lemma deficit_cost (hr : G.IsRegularOfDegree d) (hb : 2*B.card ≤ d)
    (hl : ∀ a ∉ B, L a = side a) :
    (∑ c, (d - (assigned L c).card)) * d ≤ 2 * ∑ a, (incompatible G L a).card := by
  rw [← sum_fiberwise univ (fun a => bar (L a)) (fun a => (incompatible G L a).card),
    sum_mul,mul_sum]
  apply sum_le_sum
  intro c _
  let S := univ.filter fun a => bar (L a) = c
  have hs : S = assigned L (bar c) := by
    ext a
    rw [mem_assigned,mem_filter,and_iff_right (mem_univ _),bar_flip,eq_comm]
  have hl' : d ≤ 2*S.card := by rw [hs]; exact assigned_large hb hl (bar c)
  have hh := sum_le_sum (s := S) fun a ha => local_missing hr
    (show bar (L a) = c from (mem_filter.mp ha).2)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at hh
  exact (Nat.mul_le_mul_left _ hl').trans
    ((show _ = 2 * (S.card * (d - (assigned L c).card)) by ring).le.trans
      (Nat.mul_le_mul_left _ hh))

lemma reindex_bound (hr : G.IsRegularOfDegree d)
    (e : Vert q d ≃ Colour q × Fin d) (L : Vert q d → Colour q) :
    editCount G (e.trans (slots q d)).symm ≤
      (changes (some ∘ L) e).card * d + ∑ a, (incompatible G L a).card := by
  let f := e.trans (slots q d)
  let X := changes (some ∘ L) e
  let A := flaggedEdges f X (fun a => G.neighborFinset a)
  let C := flaggedEdges f univ (incompatible G L)
  have hs : (G.comap f.symm).edgeSet \ (blockGraph q d).edgeSet ⊆
      (↑(A ∪ C) : Set (Sym2 (Vert q d))) := by
    intro w
    induction w using Sym2.ind with
    | h a b =>
      rintro ⟨huv,hne⟩
      obtain ⟨u,rfl⟩ := f.surjective a
      obtain ⟨v,rfl⟩ := f.surjective b
      change G.Adj (f.symm (f u)) (f.symm (f v)) at huv
      rw [f.symm_apply_apply,f.symm_apply_apply] at huv
      apply mem_union.mpr
      by_cases hu : u ∈ X
      · exact Or.inl (flag_mem hu ((G.mem_neighborFinset _ _).mpr huv))
      by_cases hv : v ∈ X
      · left
        rw [Sym2.eq_swap]
        exact flag_mem hv ((G.mem_neighborFinset _ _).mpr huv.symm)
      right
      have hl (a : Vert q d) (ha : a ∉ X) : side (f a) = L a := by
        have h : (some ∘ L) a = some (e a).1 :=
          Classical.byContradiction fun hn => ha (mem_filter.mpr ⟨mem_univ _,hn⟩)
        simpa [f,side] using (Option.some.inj h).symm
      refine flag_mem (mem_univ _) ((mem_incompatible G).mpr ⟨huv,fun h => hne ?_⟩)
      exact block_adj.mpr (by rw [hl u hu,hl v hv,h])
  have ha : A.card ≤ X.card*d := by
    refine le_trans (flag_count f X (fun a => G.neighborFinset a)) ?_
    simp only [G.card_neighborFinset_eq_degree,hr.degree_eq,sum_const,nsmul_eq_mul,Nat.cast_id,le_refl]
  refine (Set.ncard_le_ncard hs).trans ?_
  rw [Set.ncard_coe_finset]
  exact (card_union_le A C).trans (Nat.add_le_add ha (flag_count f univ (incompatible G L)))

theorem minimum_load (hr : G.IsRegularOfDegree d) (hm : minimizes G (Equiv.refl _))
    (hb : 2*B.card ≤ d) (hl : ∀ a ∉ B, L a = side a) :
    (wrong G).card ≤ 3 * ∑ a, (incompatible G L a).card := by
  have hn : Fintype.card (Vert q d) = Fintype.card (Colour q) * d := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using (Fintype.card_congr (slots q d)).symm
  obtain ⟨e,he⟩ := rebalance (some ∘ L) hn
  have hc := (Nat.mul_le_mul_right d he).trans (deficit_cost hr hb hl)
  have he' := (hm _).trans (reindex_bound hr e L)
  have h₀ : (wrong G).card = editCount G (Equiv.refl _) := Sparse.additions_card _ _
  rw [h₀]
  omega

#print axioms minimum_load
end KiwiLean.R552.High
