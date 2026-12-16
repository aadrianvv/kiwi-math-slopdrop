import KiwiLean.R552.ActualInsertions
import KiwiLean.R552.FiniteChanges

/-!
# Changes of edge set and actual matching cardinalities

The comparison uses ordinary undirected edges in the ambient graph. No
selection is counted unless it is feasible as a matching.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Sparse

variable {V : Type*} [Fintype V] [DecidableEq V]

def additions (G H : SimpleGraph V) : Finset (Sym2 V) :=
  (Set.toFinite (G.edgeSet \ H.edgeSet)).toFinset

omit [DecidableEq V] in
@[simp] lemma mem_additions {G H : SimpleGraph V} {e : Sym2 V} :
    e ∈ additions G H ↔ e ∈ G.edgeSet ∧ e ∉ H.edgeSet :=
  Set.Finite.mem_toFinset _

omit [DecidableEq V] in
lemma additions_card (G H : SimpleGraph V) :
    (additions G H).card = (G.edgeSet \ H.edgeSet).ncard :=
  (Set.ncard_eq_toFinset_card _).symm

lemma equal_additions {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (hH : H.IsRegularOfDegree d) :
    (additions G H).card = (additions H G).card := by
  have he (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] :
      additions A B = A.edgeFinset \ B.edgeFinset := by
    ext e
    simp
  have heq : G.edgeFinset.card = H.edgeFinset.card := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← G.sum_degrees_eq_twice_card_edges,← H.sum_degrees_eq_twice_card_edges]
    exact sum_congr rfl fun v _ => (hG.degree_eq v).trans (hH.degree_eq v).symm
  rw [he,he,card_sdiff,card_sdiff,heq,inter_comm]

/-- Every new edge in the perturbed family has been specified exactly. -/
def prescribed (G H : SimpleGraph V) (k : ℕ) (F : Finset (Sym2 V)) : ℕ :=
  Nat.card {J : SizedMatching G k // F ⊆ J.1 ∧ ∀ e ∈ J.1 \ F, e ∈ H.edgeSet}

lemma fiber_eq_prescribed {G H : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : F ⊆ additions G H) (k : ℕ) :
    fiber (additions G H) (fun J : SizedMatching G k => J.1) F = prescribed G H k F := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro J
  constructor
  · intro h
    refine ⟨h ▸ inter_subset_right, fun e he => ?_⟩
    obtain ⟨he,hne⟩ := mem_sdiff.mp he
    by_contra hn
    exact hne (h ▸ mem_inter.mpr ⟨mem_additions.mpr ⟨J.2.1.1 e he,hn⟩,he⟩)
  · rintro ⟨hsub,h⟩
    apply Subset.antisymm _ (subset_inter hF hsub)
    intro e he
    obtain ⟨he1,he2⟩ := mem_inter.mp he
    by_contra hn
    exact (mem_additions.mp he1).2 (h e (mem_sdiff.mpr ⟨he2,hn⟩))

omit [Fintype V] in
lemma prescribed_self (G : SimpleGraph V) (k : ℕ) (F : Finset (Sym2 V)) :
    Nat.card {J : SizedMatching G k // F ⊆ J.1} = prescribed G G k F := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun J =>
    ⟨fun h => ⟨h,fun e he => J.2.1.1 e (mem_sdiff.mp he).1⟩,fun h => h.1⟩

lemma common_edges (G H : SimpleGraph V) (k : ℕ) :
    fiber (additions G H) (fun J : SizedMatching G k => J.1) ∅ ≤
      fiber (additions H G) (fun J : SizedMatching H k => J.1) ∅ := by
  rw [fiber_eq_prescribed (empty_subset _),fiber_eq_prescribed (empty_subset _)]
  let f (J : {J : SizedMatching G k // ∅ ⊆ J.1 ∧ ∀ e ∈ J.1 \ ∅, e ∈ H.edgeSet}) :
      {J : SizedMatching H k // ∅ ⊆ J.1 ∧ ∀ e ∈ J.1 \ ∅, e ∈ G.edgeSet} :=
    ⟨⟨J.1.1,⟨fun e he => J.2.2 e (by simpa using he),J.1.2.1.2⟩,J.1.2.2⟩,
      empty_subset _,fun e he => J.1.2.1.1 e (mem_sdiff.mp he).1⟩
  apply Nat.card_le_card_of_injective f
  intro J J' h
  exact Subtype.ext (Subtype.ext (congrArg (fun x => x.val.val) h))

lemma prescribed_single (G H : SimpleGraph V) (k : ℕ) (e : Sym2 V) :
    prescribed G H (k+1) {e} ≤ fixedCompletionCount H {e} k := by
  have h := containing_le_completions G H {e} k
  rw [card_singleton] at h
  exact h

theorem prescribed_bound {q d : ℕ} (hd : 0 < d) (G : SimpleGraph (BlockVertices q d))
    (k : ℕ) (F : Finset (Sym2 (BlockVertices q d))) :
    (prescribed G (blockGraph q d) k F : ℝ) ≤
      (Real.exp 1 / d)^F.card * matchingCount (blockGraph q d) k := by
  by_cases hp : 0 < prescribed G (blockGraph q d) k F
  · obtain ⟨⟨J⟩,_⟩ := Nat.card_pos_iff.mp hp
    have hh := J.val.2.1.mono J.property.1
    have hk : F.card ≤ k := (card_le_card J.property.1).trans_eq J.val.2.2
    have h := prescribed_matching_upper hd hh (k-F.card)
    rw [Nat.sub_add_cancel hk] at h
    exact h
  · rw [Nat.eq_zero_of_not_pos hp,Nat.cast_zero]; positivity

#print axioms common_edges
#print axioms prescribed_bound
end KiwiLean.R552.Sparse
