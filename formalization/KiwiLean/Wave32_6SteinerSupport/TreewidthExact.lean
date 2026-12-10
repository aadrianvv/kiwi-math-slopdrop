import KiwiLean.Wave32_6SteinerSupport.TreewidthBags

namespace KiwiLean.Wave32_6

open Finset
variable {P B : Type*} [DecidableEq P] [DecidableEq B] [Fintype P]

theorem TripleSystem.order_three_blocks_equal (D : TripleSystem P B)
    (hv : Fintype.card P = 3) (a b : B) : a = b := by
  by_contra h
  have ha : D.pts a = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    simp [D.three,hv])
  have hb : D.pts b = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    simp [D.three,hv])
  have H := D.intersection_le_one h
  simp [ha,hb,hv] at H

theorem TripleSystem.coreBag_size (D : TripleSystem P B) (x y z : P) (b0 : B)
    (hv : 3 ≤ Fintype.card P) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (t : Fin 3 ⊕ B) :
    (D.coreBag x y z b0 t).card ≤ Fintype.card P-1 := by
  have hz : Sum.inl z ∈ almostAllPoints (B := B) x y :=
    inl_almostAllPoints.mpr ⟨hxz.symm,hyz.symm⟩
  have hA := almostAllPoints_card (B := B) x y hxy
  cases t with
  | inl i =>
    by_cases hi : i = 0
    · simp only [TripleSystem.coreBag,hi,ite_true]
      rw [Finset.card_insert_of_notMem inr_not_almostAllPoints,hA]
      omega
    · simp only [TripleSystem.coreBag,hi,ite_false]
      let p := if i=1 then x else y
      have hp : Sum.inl p ∉ almostAllPoints (B := B) x y := by
        intro H
        dsimp [p] at H
        split_ifs at H
        · exact (inl_almostAllPoints.mp H).1 rfl
        · exact (inl_almostAllPoints.mp H).2 rfl
      have hp' : Sum.inl p ∉ (almostAllPoints (B := B) x y).erase (.inl z) :=
        fun h => hp (Finset.mem_of_mem_erase h)
      have hB : Sum.inr b0 ∉ insert (.inl p) ((almostAllPoints (B := B) x y).erase (.inl z)) := by
        intro H
        rcases Finset.mem_insert.mp H with he | he
        · cases he
        · exact inr_not_almostAllPoints (Finset.mem_of_mem_erase he)
      rw [Finset.card_insert_of_notMem hB,Finset.card_insert_of_notMem hp',
        Finset.card_erase_of_mem hz,hA]
      omega
  | inr b =>
    by_cases h : b = b0
    · simp [TripleSystem.coreBag,h]
      omega
    · have hnot3 : Fintype.card P ≠ 3 := fun hs => h (D.order_three_blocks_equal hs b b0)
      have hnot4 := D.order_ne_four
      simp only [TripleSystem.coreBag,h,ite_false,Finset.card_disjSum,D.three,Finset.card_singleton]
      omega

open Finset
variable {P B : Type*} [DecidableEq P] [DecidableEq B] [Fintype P]

theorem TripleSystem.coreBag_block_iff (D : TripleSystem P B) (x y z : P) (b0 b : B) (i : Fin 3) :
    Sum.inr b ∈ D.coreBag x y z b0 (.inl i) ↔ b = b0 := by
  by_cases h : i = 0 <;> simp [TripleSystem.coreBag,h,inr_not_almostAllPoints]

theorem TripleSystem.leafBag_block_iff (D : TripleSystem P B) (x y z : P) (b0 b b' : B) :
    Sum.inr b ∈ D.coreBag x y z b0 (.inr b') ↔ b = b' := by
  by_cases h : b' = b0
  · subst b'; simp [TripleSystem.coreBag]
  · simp [TripleSystem.coreBag,h]

theorem TripleSystem.runningCore (D : TripleSystem P B) (x y z : P) (b0 : B)
    (hxy : x ≠ y) (v : P ⊕ B) (i j : Fin 3) (hne : i ≠ j)
    (hi : v ∈ D.coreBag x y z b0 (.inl i)) (hj : v ∈ D.coreBag x y z b0 (.inl j)) :
    v ∈ D.coreBag x y z b0 (.inl 0) := by
  cases v with
  | inr b =>
    exact (D.coreBag_block_iff x y z b0 b 0).mpr ((D.coreBag_block_iff x y z b0 b i).mp hi)
  | inl p =>
    by_contra hb
    have H (k : Fin 3) (hk : Sum.inl p ∈ D.coreBag x y z b0 (.inl k)) :
        k ≠ 0 ∧ p = (if k = 1 then x else y) := by
      have h0 : k ≠ 0 := fun h => hb (h ▸ hk)
      simp only [TripleSystem.coreBag,h0,ite_false,Finset.mem_insert,Sum.inl_ne_inr,
        false_or, Sum.inl.injEq,Finset.mem_erase] at hk
      refine ⟨h0,?_⟩
      rcases hk with h | h
      · exact h
      · exact (hb (Finset.mem_insert_of_mem h.2)).elim
    by_cases h : i = 1
    · have hp : p = x := by simpa [h] using (H i hi).2
      have nj : j ≠ 1 := fun Hj => hne (h.trans Hj.symm)
      have hpy : p = y := by simpa [nj] using (H j hj).2
      exact hxy (hp.symm.trans hpy)
    · by_cases hj1 : j = 1
      · have hp : p = y := by simpa [h] using (H i hi).2
        have hpx : p = x := by simpa [hj1] using (H j hj).2
        exact hxy (hpx.symm.trans hp)
      · have hi2 : i = 2 := by
          have h0 := (H i hi).1
          fin_cases i <;> first | rfl | contradiction
        have hj2 : j = 2 := by
          have h0 := (H j hj).1
          fin_cases j <;> first | rfl | contradiction
        exact hne (hi2.trans hj2.symm)

theorem TripleSystem.runningLeaf (D : TripleSystem P B) (x y z : P) (b0 : B)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx0 : x ∈ D.pts b0) (hy0 : y ∈ D.pts b0) (hz0 : z ∈ D.pts b0)
    (v : P ⊕ B) (b : B) (hv : v ∈ D.coreBag x y z b0 (.inr b))
    (hother : ∃ t ≠ Sum.inr b, v ∈ D.coreBag x y z b0 t) :
    v ∈ D.coreBag x y z b0 (.inl (D.branchParent x y b0 b)) := by
  cases v with
  | inl p =>
    have hb : b ≠ b0 := by
      intro he
      simp [TripleSystem.coreBag,he] at hv
    have hp : p ∈ D.pts b := by simpa [TripleSystem.coreBag,hb] using hv
    exact D.leaf_points_in_parent x y z p b0 b hxy hxz hyz hx0 hy0 hz0 hb hp
  | inr a =>
    have hab := (D.leafBag_block_iff x y z b0 a b).mp hv
    subst a
    obtain ⟨t,ht,htv⟩ := hother
    cases t with
    | inl i =>
      have he := (D.coreBag_block_iff x y z b0 b i).mp htv
      rw [he]
      exact (D.coreBag_block_iff x y z b0 b0 _).mpr rfl
    | inr b' =>
      have he := (D.leafBag_block_iff x y z b0 b b').mp htv
      exact (ht (congrArg Sum.inr he.symm)).elim

open Finset
variable {P B : Type u} [DecidableEq P] [DecidableEq B] [Fintype P] [Fintype B]

noncomputable def TripleSystem.explicitTreeDecomp (D : TripleSystem P B)
    (x y z : P) (b0 : B)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∈ D.pts b0) (hy : y ∈ D.pts b0) (hz : z ∈ D.pts b0) :
    TreeDecomp D.graph (branchTree (D.branchParent x y b0)) where
  tree := branchTree_isTree _
  bag := D.coreBag x y z b0
  covers := D.cover_by_core_bags x y z b0
  edge_bag := D.edges_in_core_bags x y z b0
  support_connected v a b := branch_support_connected _ _ v
    (D.runningLeaf x y z b0 hxy hxz hyz hx hy hz v)
    (D.runningCore x y z b0 hxy v) a b

def HasFiniteTreewidth {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  (∃ (I : Type u) (_ : Fintype I) (T : SimpleGraph I) (D : TreeDecomp G T),
    ∀ i, (D.bag i).card ≤ k+1) ∧
  ∀ (I : Type u) (_ : Fintype I) (T : SimpleGraph I) (D : TreeDecomp G T),
    ∃ i, k+1 ≤ (D.bag i).card

theorem TripleSystem.treewidth_exact (D : TripleSystem P B)
    (hv : 3 ≤ Fintype.card P) : HasFiniteTreewidth D.graph (Fintype.card P-2) := by
  classical
  constructor
  · obtain ⟨x,y,hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card P)
    let b0 := D.pairBlock x y hxy
    have H := D.pairBlock_owns x y hxy
    obtain ⟨z,hz,hxz,hyz⟩ : ∃ z ∈ D.pts b0, x ≠ z ∧ y ≠ z := by
      by_contra! h
      have hh : D.pts b0 ⊆ {x,y} := fun a ha => by
        by_cases he : x = a
        · exact Finset.mem_insert.mpr (Or.inl he.symm)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (h a ha he).symm))
      have hc := Finset.card_le_card hh
      rw [D.three,Finset.card_pair hxy] at hc
      omega
    let C := D.explicitTreeDecomp x y z b0 hxy hxz hyz H.1 H.2 hz
    refine ⟨Fin 3 ⊕ B,inferInstance,_,C,?_⟩
    intro i
    have H := D.coreBag_size x y z b0 hv hxy hxz hyz i
    change (D.coreBag x y z b0 i).card ≤ _
    omega
  · intro I _ T C
    obtain ⟨a,ha⟩ := C.haven_bag_lower (D.haven hv)
    exact ⟨a,ha⟩

end KiwiLean.Wave32_6
