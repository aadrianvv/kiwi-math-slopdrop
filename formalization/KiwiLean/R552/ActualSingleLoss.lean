import KiwiLean.R552.BlockCompletions
import KiwiLean.R552.SingleLoss

/-! # The single-edge loss on the actual block graph

The two endpoint deletion vectors come from the sides of the actual
edge. A wrong edge is either a same-side edge or an opposite-side edge
joining two different blocks. Both possibilities have the uniform loss.
-/

set_option autoImplicit false

open Set Finset SimpleGraph
open scoped BigOperators
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [Fintype V] in
@[simp] theorem covered_singleton (e : Sym2 V) :
    covered ({e} : Finset (Sym2 V)) = e.toFinset := by
  ext v
  simp

/-- Completing a fixed genuine edge is exactly choosing a matching
containing that edge. -/
theorem count_containing_one (H : SimpleGraph V) {e : Sym2 V}
    (he : e ∈ H.edgeSet) (k : ℕ) :
    Nat.card {J : SizedMatching H (k+1) // e ∈ J.1} =
      fixedCompletionCount H {e} k := by
  apply Nat.card_congr
  let f (J : {J : SizedMatching H (k+1) // e ∈ J.1}) :
      {M : SizedMatching H k // Disjoint (covered {e}) (covered M.1)} := by
    let M := J.1.1.erase e
    have hm : IsMatching H M := J.1.2.1.mono (Finset.erase_subset _ _)
    have hk : M.card = k := by rw [Finset.card_erase_of_mem J.2,J.1.2.2,Nat.add_sub_cancel]
    refine ⟨⟨M,hm,hk⟩,Finset.disjoint_left.mpr ?_⟩
    intro v hv hv'
    obtain ⟨g,hg,hvg⟩ := mem_covered.mp hv'
    have hvg' := Finset.mem_erase.mp hg
    rw [covered_singleton,Sym2.mem_toFinset] at hv
    exact J.1.2.1.2 hvg'.2 J.2 hvg'.1 hvg hv
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro J J' h
    apply Subtype.ext
    apply Subtype.ext
    have heq := congrArg (fun J : {M : SizedMatching H k // Disjoint (covered {e}) (covered M.1)} =>
      J.1.1) h
    exact (Finset.insert_erase J.2).symm.trans <|
      (congrArg (insert e) heq).trans (Finset.insert_erase J'.2)
  · intro M
    have hi : Insertable H M.1.1 e := by
      refine ⟨he,?_⟩
      intro v hv
      apply mem_free.mpr
      intro g hg hvg
      exact Finset.disjoint_left.mp M.2
        (by simpa only [covered_singleton,Sym2.mem_toFinset] using hv) (mem_covered.mpr ⟨g,hg,hvg⟩)
    let J : SizedMatching H (k+1) :=
      ⟨insert e M.1.1,hi.isMatching M.1.2.1,by
        rw [Finset.card_insert_of_notMem hi.notMem,M.1.2.2]⟩
    exact ⟨⟨J,Finset.mem_insert_self _ _⟩,Subtype.ext (Subtype.ext (Finset.erase_insert hi.notMem))⟩

namespace Sparse

variable {q d k s : ℕ}

private def leftSlot (x : BlockVertices q d) (i : Fin q) : Finset (Fin d) :=
  Finset.univ.filter fun a => ((i, Sum.inl a) : BlockVertices q d) = x

private def rightSlot (x : BlockVertices q d) (i : Fin q) : Finset (Fin d) :=
  Finset.univ.filter fun a => ((i, Sum.inr a) : BlockVertices q d) = x

private def leftBump (x : BlockVertices q d) : Fin q → ℕ :=
  match x.2 with | .inl _ => bump x.1 | .inr _ => 0

private def rightBump (x : BlockVertices q d) : Fin q → ℕ :=
  match x.2 with | .inl _ => 0 | .inr _ => bump x.1

private lemma leftSlot_card (x : BlockVertices q d) (i : Fin q) :
    (leftSlot x i).card = leftBump x i := by
  rcases x with ⟨j,a | a⟩
  · by_cases h : i = j
    · have he : leftSlot (j,Sum.inl a) i = {a} := by
        ext t; simp [leftSlot,h]
      rw [he]
      simp [leftBump,bump,h]
    · have he : leftSlot (j,Sum.inl a) i = ∅ := by
        ext t; simp [leftSlot,h]
      simp [he,leftBump,bump,h]
  · have he : leftSlot (j,Sum.inr a) i = ∅ := by ext t; simp [leftSlot]
    simp [he,leftBump]

private lemma rightSlot_card (x : BlockVertices q d) (i : Fin q) :
    (rightSlot x i).card = rightBump x i := by
  rcases x with ⟨j,a | a⟩
  · have he : rightSlot (j,Sum.inl a) i = ∅ := by ext t; simp [rightSlot]
    simp [he,rightBump]
  · by_cases h : i = j
    · have he : rightSlot (j,Sum.inr a) i = {a} := by
        ext t; simp [rightSlot,h]
      rw [he]
      simp [rightBump,bump,h]
    · have he : rightSlot (j,Sum.inr a) i = ∅ := by
        ext t; simp [rightSlot,h]
      simp [he,rightBump,bump,h]

private theorem leftRemoved (x y : BlockVertices q d) (h : x ≠ y) :
    (fun i => (removedLeft {s(x,y)} i).card) = leftBump x + leftBump y := by
  funext i
  have he : removedLeft {s(x,y)} i = leftSlot x i ∪ leftSlot y i := by
    ext a
    simp [leftSlot,removedLeft,Sym2.mem_iff]
  have hd : Disjoint (leftSlot x i) (leftSlot y i) :=
    Finset.disjoint_left.mpr fun a hx hy =>
      h ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  rw [he,Finset.card_union_of_disjoint hd,leftSlot_card,leftSlot_card]
  rfl

private theorem rightRemoved (x y : BlockVertices q d) (h : x ≠ y) :
    (fun i => (removedRight {s(x,y)} i).card) = rightBump x + rightBump y := by
  funext i
  have he : removedRight {s(x,y)} i = rightSlot x i ∪ rightSlot y i := by
    ext a
    simp [rightSlot,removedRight,Sym2.mem_iff]
  have hd : Disjoint (rightSlot x i) (rightSlot y i) :=
    Finset.disjoint_left.mpr fun a hx hy =>
      h ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  rw [he,Finset.card_union_of_disjoint hd,rightSlot_card,rightSlot_card]
  rfl

private theorem singleton_completions {x y : BlockVertices q d} (h : x ≠ y) :
    fixedCompletionCount (blockGraph q d) {s(x,y)} k =
      completions d (leftBump x + leftBump y) (rightBump x + rightBump y) k := by
  rw [completions_eq_coeff, fixedCompletionCount_blockGraph,← leftRemoved x y h,← rightRemoved x y h]
  rfl

private theorem completions_swap (a b : Fin q → ℕ) :
    completions d a b k = completions d b a k := by
  unfold completions
  refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  unfold rect
  rw [Nat.mul_comm ((d - a i).choose (j i))]

theorem correct_single_completion (hd : 0 < d)
    {e : Sym2 (BlockVertices q d)} (he : e ∈ (blockGraph q d).edgeSet) (k : ℕ) :
    (fixedCompletionCount (blockGraph q d) {e} k : ℝ) = edgeCount q d (k+1) := by
  rcases e with ⟨x,y⟩
  change (blockGraph q d).Adj x y at he
  rw [singleton_completions he.ne]
  rcases x with ⟨i,a | a⟩ <;> rcases y with ⟨j,b | b⟩
  · simp [blockGraph,sameIndex,completeBipartiteGraph_adj] at he
  · have hij : i = j := he.1
    subst j
    simpa [leftBump,rightBump] using block_single hd k i
  · have hij : i = j := he.1
    subst j
    simpa [leftBump,rightBump] using block_single hd k i
  · simp [blockGraph,sameIndex,completeBipartiteGraph_adj] at he

theorem wrong_single_completion (hd : 12 ≤ d) (hs : 3*s ≤ q*d) (hk : k+1+s = q*d)
    {e : Sym2 (BlockVertices q d)} (hne : ¬ e.IsDiag)
    (he : e ∉ (blockGraph q d).edgeSet) :
    (fixedCompletionCount (blockGraph q d) {e} k : ℝ) ≤ edgeCount q d (k+1) * (1 - loss q s) := by
  rcases e with ⟨x,y⟩
  change ¬ (blockGraph q d).Adj x y at he
  have hxy : x ≠ y := fun hxy => hne (Sym2.mk_isDiag_iff.mpr hxy)
  rw [singleton_completions hxy]
  rcases x with ⟨i,a | a⟩ <;> rcases y with ⟨j,b | b⟩
  · simpa [leftBump,rightBump] using one_wrong hd hs hk i j
  · have hij : i ≠ j := by
      simpa [blockGraph,sameIndex,completeBipartiteGraph_adj] using he
    simpa [leftBump,rightBump] using cross_loss hd hs hk hij
  · have hij : j ≠ i := by
      simpa [blockGraph,sameIndex,completeBipartiteGraph_adj,ne_comm] using he
    simpa [leftBump,rightBump] using cross_loss hd hs hk hij
  · have h := one_wrong hd hs hk i j
    rw [completions_swap] at h
    simpa [leftBump,rightBump] using h

theorem correct_single_count (hd : 0 < d)
    {e : Sym2 (BlockVertices q d)} (he : e ∈ (blockGraph q d).edgeSet) (k : ℕ) :
    (Nat.card {J : SizedMatching (blockGraph q d) (k+1) // e ∈ J.1} : ℝ)
      = edgeCount q d (k+1) := by
  rw [count_containing_one _ he,correct_single_completion hd he]

#print axioms correct_single_count
#print axioms wrong_single_completion

end Sparse
end KiwiLean.R552
