import KiwiLean.Wave51_2ForestSupport.ForestWords

namespace KiwiLean.Wave51_2

mutual
/-- Rooted ordered trees, whose children form an ordered forest. -/
inductive PlaneTree where
  | node : PlaneForest → PlaneTree

/-- Ordered forests as lists with tree-valued entries. -/
inductive PlaneForest where
  | nil : PlaneForest
  | cons : PlaneTree → PlaneForest → PlaneForest
end

def PlaneForest.count : PlaneForest → ℕ
  | .nil => 0
  | .cons _ f => f.count+1

mutual
def PlaneTree.word : PlaneTree → List ℤ
  | .node f => ((f.count : ℤ)-1) :: f.word

def PlaneForest.word : PlaneForest → List ℤ
  | .nil => []
  | .cons t f => t.word ++ f.word
end

def PlaneForest.trees : PlaneForest → List PlaneTree
  | .nil => []
  | .cons t f => t::f.trees

def PlaneForest.ofTrees : List PlaneTree → PlaneForest
  | [] => .nil
  | t::ts => .cons t (ofTrees ts)

theorem PlaneForest.eta : ∀ f : PlaneForest, ofTrees f.trees = f
  | .nil => rfl
  | .cons t f => by rw [trees,ofTrees,eta f]

theorem PlaneForest.trees_ofTrees (l : List PlaneTree) : (ofTrees l).trees = l := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [ofTrees,trees,ih]

theorem PlaneForest.count_eq_len : ∀ f : PlaneForest, f.count = f.trees.length
  | .nil => rfl
  | .cons t f => by simp only [count,trees,List.length_cons,count_eq_len f]

theorem PlaneForest.word_eq_flatten : ∀ f : PlaneForest, f.word = (f.trees.map PlaneTree.word).flatten
  | .nil => rfl
  | .cons t f => by simp only [word,trees,List.map_cons,List.flatten_cons,word_eq_flatten f]

theorem block_root_iff (m : ℕ) (w : List ℤ) :
    TreeBlock (((m : ℤ)-1)::w) ↔ ForestWord m w := by
  unfold TreeBlock ForestWord
  simp only [List.mem_cons,List.sum_cons,List.length_cons]
  constructor
  · intro H
    refine ⟨fun a h => H.1 _ (Or.inr h),by have hs := H.2.1; omega,?_⟩
    intro k hk
    have Hk := H.2.2 (k+1) (by omega)
    rw [List.take_succ_cons,List.sum_cons] at Hk
    omega
  · intro H
    refine ⟨?_,by have hs := H.2.1; omega,?_⟩
    · intro a ha
      rcases ha with rfl | ha
      · omega
      · exact H.1 a ha
    · intro k hk
      cases k with
      | zero => simp
      | succ k =>
        rw [List.take_succ_cons,List.sum_cons]
        have := H.2.2 k (by omega)
        omega

mutual
theorem PlaneTree.valid : ∀ t : PlaneTree, TreeBlock t.word
  | .node f => (block_root_iff _ _).2 (PlaneForest.valid f)

theorem PlaneForest.valid : ∀ f : PlaneForest, ForestWord f.count f.word
  | .nil => (forest_zero_iff _).2 rfl
  | .cons t f => concat_tree_forest (PlaneTree.valid t) (PlaneForest.valid f)
end

theorem mem_flatten_len {l : List (List ℤ)} {a : List ℤ} (ha : a ∈ l) :
    a.length ≤ l.flatten.length := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.flatten_cons,List.length_append]
    rcases List.mem_cons.mp ha with rfl | ht
    · omega
    · have := ih ht
      omega

theorem treeWord_surjective (w : List ℤ) (h : TreeBlock w) :
    ∃ t : PlaneTree, t.word = w := by
  induction k : w.length using Nat.strong_induction_on generalizing w with
  | h k ih =>
    cases w with
    | nil => simp [TreeBlock] at h
    | cons a w =>
      let m := (a+1).toNat
      have ha := h.1 a (by simp)
      have he : a = (m : ℤ)-1 := by
        dsimp [m]
        rw [Int.toNat_of_nonneg (by omega)]
        ring
      have hf : ForestWord m w := (block_root_iff m w).1 (by rwa [← he])
      obtain ⟨ls,hl,hw,hb⟩ := exists_blocks hf
      have H (v : {a : List ℤ // a ∈ ls}) : ∃ t : PlaneTree, t.word = v.val := by
        have hle := mem_flatten_len v.property
        rw [hw] at hle
        exact ih v.val.length (by simp only [List.length_cons] at k; omega)
          v.val (hb _ v.property) rfl
      let f : List PlaneTree := ls.attach.map (fun v => Classical.choose (H v))
      have hlen : f.length = ls.length := by simp [f]
      have hmap : f.map PlaneTree.word = ls := by
        unfold f
        have hed : ls.attach.map Subtype.val = ls := by simp
        calc
          _ = ls.attach.map Subtype.val := by
            rw [List.map_map]
            apply List.map_congr_left
            intro v _
            exact Classical.choose_spec (H v)
          _ = _ := hed
      refine ⟨.node (PlaneForest.ofTrees f),?_⟩
      rw [PlaneTree.word, (PlaneForest.ofTrees f).word_eq_flatten, PlaneForest.trees_ofTrees, hmap, hw]
      have hc : (PlaneForest.ofTrees f).count = m := by
        rw [PlaneForest.count_eq_len,PlaneForest.trees_ofTrees,hlen,hl]
      rw [hc,← he]

theorem treeWord_injective : Function.Injective PlaneTree.word := by
  intro t
  induction hk : t.word.length using Nat.strong_induction_on generalizing t with
  | h k ih =>
    intro u H
    cases t with
    | node f =>
      cases u with
      | node g =>
        have H' := List.cons.inj H
        have hf : ∀ v ∈ f.trees.map PlaneTree.word, TreeBlock v := by
          intro v hv
          obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
          exact x.valid
        have hg : ∀ v ∈ g.trees.map PlaneTree.word, TreeBlock v := by
          intro v hv
          obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
          exact x.valid
        have hfEq:= f.word_eq_flatten
        have hgEq:= g.word_eq_flatten
        have Hflat : (f.trees.map PlaneTree.word).flatten = (g.trees.map PlaneTree.word).flatten :=
          hfEq.symm.trans (H'.2.trans hgEq)
        have Hgroups := flatten_inj hf hg Hflat
        have Hsmall (t : PlaneTree) (ht : t ∈ f.trees) : t.word.length < k := by
          have h := mem_flatten_len (List.mem_map.mpr ⟨t,ht,rfl⟩ : t.word ∈ f.trees.map PlaneTree.word)
          rw [← hfEq] at h
          rw [PlaneTree.word,List.length_cons] at hk
          omega
        have pair : ∀ a b : List PlaneTree, (∀ t ∈ a, t.word.length < k) →
            a.map PlaneTree.word = b.map PlaneTree.word → a = b := by
          intro a
          induction a with
          | nil =>
            intro b _ hh
            simpa using hh
          | cons x s ihL =>
            intro b hsmall hmap
            cases b with
            | nil => simp at hmap
            | cons y r =>
              obtain ⟨hxy,hsr⟩ := List.cons.inj hmap
              have he := ih x.word.length (hsmall x (by simp)) (t := x) rfl hxy
              have hh := ihL r (fun t ht => hsmall t (List.mem_cons_of_mem _ ht)) hsr
              rw [he,hh]
        have Htree := pair _ _ Hsmall Hgroups
        have hfg := congrArg PlaneForest.ofTrees Htree
        exact congrArg PlaneTree.node (by simpa only [PlaneForest.eta] using hfg)

noncomputable def planeTreePreorderEquiv : PlaneTree ≃ {w : List ℤ // TreeBlock w} := by
  apply Equiv.ofBijective (fun t : PlaneTree => (⟨t.word,t.valid⟩ : {w : List ℤ // TreeBlock w}))
  exact ⟨fun _ _ h => treeWord_injective (congrArg Subtype.val h),fun w => by
    obtain ⟨t,ht⟩ := treeWord_surjective w.val w.property
    exact ⟨t,Subtype.ext ht⟩⟩

end KiwiLean.Wave51_2


namespace KiwiLean.Wave51_2

theorem forestWord_surjective (w : List ℤ) (m : ℕ) (h : ForestWord m w) :
    ∃ f : PlaneForest, f.count = m ∧ f.word = w := by
  obtain ⟨ls,hl,hw,hb⟩ := exists_blocks h
  have H (v : {a : List ℤ // a ∈ ls}) : ∃ t : PlaneTree, t.word = v.val :=
    treeWord_surjective v.val (hb _ v.property)
  let f : List PlaneTree := ls.attach.map (fun v => Classical.choose (H v))
  have hlen : f.length = ls.length := by simp [f]
  have hmap : f.map PlaneTree.word = ls := by
    unfold f
    have hed : ls.attach.map Subtype.val = ls := by simp
    calc
      _ = ls.attach.map Subtype.val := by
        rw [List.map_map]
        apply List.map_congr_left
        intro v _
        exact Classical.choose_spec (H v)
      _ = _ := hed
  refine ⟨PlaneForest.ofTrees f,?_,?_⟩
  · rw [PlaneForest.count_eq_len,PlaneForest.trees_ofTrees,hlen,hl]
  · rw [PlaneForest.word_eq_flatten,PlaneForest.trees_ofTrees,hmap,hw]

theorem forestWord_injective : Function.Injective PlaneForest.word := by
  intro f g H
  have valid (x : PlaneForest) : ∀ v ∈ x.trees.map PlaneTree.word, TreeBlock v := by
    intro v hv
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
    exact t.valid
  rw [PlaneForest.word_eq_flatten,PlaneForest.word_eq_flatten] at H
  have hs := flatten_inj (valid f) (valid g) H
  have ht := List.map_injective_iff.mpr treeWord_injective hs
  simpa only [PlaneForest.eta] using congrArg PlaneForest.ofTrees ht

noncomputable def forestPreorderEquiv (m : ℕ) :
    {f : PlaneForest // f.count = m} ≃ {w : List ℤ // ForestWord m w} := by
  let f (x : {f : PlaneForest // f.count = m}) : {w : List ℤ // ForestWord m w} :=
    ⟨x.val.word, by simpa only [x.property] using x.val.valid⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    exact Subtype.ext (forestWord_injective (congrArg Subtype.val he))
  · intro w
    obtain ⟨g, hgm, hw⟩ := forestWord_surjective w.val m w.property
    exact ⟨⟨g,hgm⟩,Subtype.ext hw⟩

end KiwiLean.Wave51_2
