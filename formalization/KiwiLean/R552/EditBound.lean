import KiwiLean.R552.BalancedLabels

/-!
# An exact uniform near-block edit estimate

For the relabeled graph, every wrong edge touches a changed vertex or
comes from one of the counted failed incidences. Counting the first set
by undirected stars needs no factor of two.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Rounding
open Switch

variable {V W : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q d : ℕ}

section
variable [DecidableEq W]

def flaggedEdges (e : V ≃ W) (S : Finset V) (f : V → Finset V) : Finset (Sym2 W) :=
  S.biUnion fun a => (f a).image (fun b => s(e a,e b))

omit [DecidableEq V] [Fintype V] in
lemma flag_mem {e : V ≃ W} {S : Finset V} {f : V → Finset V} {a b : V}
    (ha : a ∈ S) (hb : b ∈ f a) : s(e a,e b) ∈ flaggedEdges e S f :=
  mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨b,hb,rfl⟩⟩

omit [DecidableEq V] [Fintype V] in
lemma flag_count (e : V ≃ W) (S : Finset V) (f : V → Finset V) :
    (flaggedEdges e S f).card ≤ ∑ a ∈ S, (f a).card := by
  refine card_biUnion_le.trans ?_
  exact sum_le_sum fun _ _ => card_image_le

end

theorem wrong_edges (hr : G.IsRegularOfDegree d) (e : V ≃ BlockVertices q d) (X : Finset V)
    (he : ∀ a b, a ∉ X → b ∉ X → a ∈ regularSet G d ∧ b ∈ regularSet G d ∧
        (Faces G d a b → (blockGraph q d).Adj (e a) (e b))) :
    ((G.comap e.symm).edgeSet \ (blockGraph q d).edgeSet).ncard ≤
      X.card * d + ∑ a, (fails G d a).card := by
  let L := flaggedEdges e X (fun a => G.neighborFinset a)
  let R := flaggedEdges e univ (fails G d)
  have hc : (G.comap e.symm).edgeSet \ (blockGraph q d).edgeSet ⊆
      (↑(L ∪ R) : Set (Sym2 (BlockVertices q d))) := by
    intro w
    induction w using Sym2.inductionOn with
    | _ u v =>
      rintro ⟨huv,hne⟩
      obtain ⟨a,rfl⟩ := e.surjective u
      obtain ⟨b,rfl⟩ := e.surjective v
      change G.Adj (e.symm (e a)) (e.symm (e b)) at huv
      rw [e.symm_apply_apply,e.symm_apply_apply] at huv
      have hb := (G.mem_neighborFinset a b).mpr huv
      apply mem_union.mpr
      by_cases ha' : a ∈ X
      · exact Or.inl (flag_mem ha' hb)
      by_cases hb' : b ∈ X
      · left
        rw [Sym2.eq_swap]
        exact flag_mem hb' ((G.mem_neighborFinset b a).mpr huv.symm)
      right
      apply flag_mem (mem_univ _)
      by_contra hn
      obtain ⟨_,hg,hf⟩ := he a b ha' hb'
      exact hne (hf (faces_of_not_fails G hb ((mem_regularSet G).mp hg) hn))
  have hl : L.card ≤ X.card*d := by
    refine le_trans (flag_count e X (fun a => G.neighborFinset a)) ?_
    simp only [G.card_neighborFinset_eq_degree,hr.degree_eq,sum_const,nsmul_eq_mul,Nat.cast_id,le_refl]
  refine (Set.ncard_le_ncard hc).trans ?_
  rw [Set.ncard_coe_finset]
  exact (card_union_le L R).trans (Nat.add_le_add hl (flag_count e univ (fails G d)))

theorem Small.near_block (h : Small G d) (hn : Fintype.card V = 2*q*d) :
    ∃ e : BlockVertices q d ≃ V,
      (((G.comap e).edgeSet \ (blockGraph q d).edgeSet).ncard : ℝ) ≤
        4024 * errorRatio G d * (d:ℝ)^2 := by
  obtain ⟨e,X,hx,he⟩ := h.balanced_labels hn
  refine ⟨e.symm,(Nat.cast_le.mpr (wrong_edges h.regular e X he)).trans ?_⟩
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sum]
  linarith [h.global_fails,mul_le_mul_of_nonneg_right hx h.pos.le]

#print axioms Small.near_block
end KiwiLean.R552.Rounding
