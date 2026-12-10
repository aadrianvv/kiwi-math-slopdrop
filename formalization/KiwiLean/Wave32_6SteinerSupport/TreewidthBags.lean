import KiwiLean.Wave32_6SteinerSupport.TreewidthLower

namespace KiwiLean.Wave32_6

open Finset
open scoped Sym2

variable {B : Type*}

def branchTree (parent : B → Fin 3) : SimpleGraph (Fin 3 ⊕ B) where
  Adj
    | .inl a, .inl b => (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
    | .inl a, .inr b => a = parent b
    | .inr b, .inl a => a = parent b
    | .inr _, .inr _ => False
  symm := ⟨by intros a b h; cases a <;> cases b <;> first | exact h | exact h.symm⟩
  loopless := ⟨by intro a h; cases a <;> simp_all⟩

theorem branchTree_connected (parent : B → Fin 3) : (branchTree parent).Connected := by
  let G := branchTree parent
  have H (v : Fin 3 ⊕ B) : G.Reachable (.inl 0) v := by
    have Hcore (i : Fin 3) : G.Reachable (.inl 0) (.inl i) := by
      by_cases he : i = 0
      · subst i; exact SimpleGraph.Reachable.rfl
      · exact (show G.Adj (.inl 0) (.inl i) from Or.inl ⟨rfl,he⟩).reachable
    cases v with
    | inl i => exact Hcore i
    | inr b => exact (Hcore (parent b)).trans (show G.Adj (.inl (parent b)) (.inr b) from rfl).reachable
  exact { preconnected := fun a b => (H a).symm.trans (H b), nonempty := ⟨.inl 0⟩ }

def branchEdges (parent : B → Fin 3) : Fin 2 ⊕ B → Sym2 (Fin 3 ⊕ B)
  | .inl i => s(.inl 0,.inl i.succ)
  | .inr b => s(.inl (parent b),.inr b)

theorem branchEdges_inj (parent : B → Fin 3) : Function.Injective (branchEdges parent) := by
  intro u v H
  cases u <;> cases v <;> simp only [branchEdges,Sym2.eq_iff,Sum.inl.injEq,Sum.inr.injEq,
    Sum.inl_ne_inr,Sum.inr_ne_inl,false_and,and_false,or_false] at H ⊢
  · rcases H with ⟨_,h⟩ | ⟨h,_⟩
    · exact Fin.succ_injective _ h
    · exact (Fin.succ_ne_zero _ h.symm).elim
  · exact H.2

theorem branchEdges_range (parent : B → Fin 3) :
    Set.range (branchEdges parent) = (branchTree parent).edgeSet := by
  ext e
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact (branchTree parent).mem_edgeSet.mpr (Or.inl ⟨rfl,Fin.succ_ne_zero _⟩)
    | inr b => exact (branchTree parent).mem_edgeSet.mpr rfl
  · induction e with
    | h a b =>
      intro H
      have h := (branchTree parent).mem_edgeSet.mp H
      cases a with
      | inl i =>
        cases b with
        | inl j =>
          rcases h with ⟨rfl,hj⟩ | ⟨rfl,hi⟩
          · obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hj
            exact ⟨.inl j,rfl⟩
          · obtain ⟨i,rfl⟩ := Fin.exists_succ_eq.mpr hi
            exact ⟨.inl i,Sym2.eq_swap⟩
        | inr b =>
          have he : i = parent b := h
          subst i
          exact ⟨.inr b,rfl⟩
      | inr a =>
        cases b with
        | inl j =>
          have he : j = parent a := h
          subst j
          exact ⟨.inr a,Sym2.eq_swap⟩
        | inr b => exact (show False from h).elim

theorem branchTree_isTree [Fintype B] (parent : B → Fin 3) : (branchTree parent).IsTree := by
  classical
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨branchTree_connected parent,?_⟩
  have H := Nat.card_congr (Equiv.ofInjective (branchEdges parent) (branchEdges_inj parent))
  rw [branchEdges_range] at H
  rw [← H]
  simp
  omega

open Finset
variable {P B : Type*} [DecidableEq P] [DecidableEq B] [Fintype P]

omit [DecidableEq B] [Fintype P] in
/-- The numerically small obstruction: two different triples share at most one point. -/
theorem TripleSystem.intersection_le_one (D : TripleSystem P B) {a b : B} (h : a ≠ b) :
    (D.pts a ∩ D.pts b).card ≤ 1 := by
  by_contra! h'
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp h'
  have HA := D.pairBlock_eq x y hxy (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
  have HB := D.pairBlock_eq x y hxy (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
  exact h (HA.trans HB.symm)

omit [DecidableEq B] in
theorem TripleSystem.order_ne_four (D : TripleSystem P B) : Fintype.card P ≠ 4 := by
  classical
  intro hv
  obtain ⟨x,y,hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card P)
  let a := D.pairBlock x y hxy
  have ha := D.pairBlock_owns x y hxy
  have extpt : ∃ z, z ∉ D.pts a := by
    by_contra! h
    have H := Finset.eq_univ_of_forall h
    have hc := D.three a
    rw [H,Finset.card_univ,hv] at hc
    omega
  obtain ⟨z,hz⟩ := extpt
  have hxz : x ≠ z := fun h => hz (h ▸ ha.1)
  let b := D.pairBlock x z hxz
  have hb := D.pairBlock_owns x z hxz
  have hab : a ≠ b := fun he => hz (he.symm ▸ hb.2)
  have HI := D.intersection_le_one hab
  have HU := Finset.card_le_univ (D.pts a ∪ D.pts b)
  have H := Finset.card_union_add_card_inter (D.pts a) (D.pts b)
  rw [D.three,D.three] at H
  omega

/-- Which of the three core bags receives this leaf bag. The common
block is a dummy leaf, attached at the centre. -/
def TripleSystem.branchParent (D : TripleSystem P B) (x y : P) (b0 : B) (b : B) : Fin 3 :=
  if b = b0 then 0 else if x ∈ D.pts b then 1 else if y ∈ D.pts b then 2 else 0

/-- Centre: all other points and the common block. Side cores: swap the
third point of the common block for x or y. All other blocks use a
four-vertex incident leaf bag. -/
def TripleSystem.coreBag (D : TripleSystem P B) (x y z : P) (b0 : B) :
    (Fin 3 ⊕ B) → Finset (P ⊕ B)
  | .inl i =>
    if i = 0 then insert (.inr b0) (almostAllPoints x y)
    else insert (.inr b0) (insert (.inl (if i = 1 then x else y)) ((almostAllPoints x y).erase (.inl z)))
  | .inr b =>
    if b = b0 then {Sum.inr b0}
    else (D.pts b).disjSum {b}

open Finset
variable {P B : Type*} [DecidableEq P] [DecidableEq B] [Fintype P]

omit [DecidableEq B] in
theorem inl_almostAllPoints {x y p : P} :
    Sum.inl p ∈ almostAllPoints (B := B) x y ↔ p ≠ x ∧ p ≠ y := by
  simp [almostAllPoints]

omit [DecidableEq B] in
theorem inr_not_almostAllPoints {x y : P} {b : B} :
    Sum.inr b ∉ almostAllPoints x y := by
  simp [almostAllPoints]

theorem TripleSystem.cover_by_core_bags (D : TripleSystem P B) (x y z : P) (b0 : B)
    (v : P ⊕ B) : ∃ t, v ∈ D.coreBag x y z b0 t := by
  cases v with
  | inl p =>
    by_cases h : p = x
    · subst p
      refine ⟨.inl 1,?_⟩
      simp [TripleSystem.coreBag]
    · by_cases hy : p = y
      · subst p
        refine ⟨.inl 2,?_⟩
        simp [TripleSystem.coreBag]
      · refine ⟨.inl 0,?_⟩
        exact Finset.mem_insert_of_mem (inl_almostAllPoints.mpr ⟨h,hy⟩)
  | inr b =>
    refine ⟨.inr b,?_⟩
    by_cases he : b = b0
    · simp [TripleSystem.coreBag, he]
    · simp [TripleSystem.coreBag,he]

theorem TripleSystem.edges_in_core_bags (D : TripleSystem P B) (x y z : P) (b0 : B)
    {u v : P ⊕ B} (h : D.graph.Adj u v) :
    ∃ t, u ∈ D.coreBag x y z b0 t ∧ v ∈ D.coreBag x y z b0 t := by
  have H (p : P) (b : B) (hp : p ∈ D.pts b) :
      ∃ t, Sum.inl p ∈ D.coreBag x y z b0 t ∧ Sum.inr b ∈ D.coreBag x y z b0 t := by
    by_cases hb : b = b0
    · subst b
      by_cases h : p = x
      · subst p
        exact ⟨.inl 1,by simp [TripleSystem.coreBag],by simp [TripleSystem.coreBag]⟩
      · by_cases hy : p = y
        · subst p
          exact ⟨.inl 2,by simp [TripleSystem.coreBag],by simp [TripleSystem.coreBag]⟩
        · exact ⟨.inl 0,Finset.mem_insert_of_mem (inl_almostAllPoints.mpr ⟨h,hy⟩),Finset.mem_insert_self _ _⟩
    · exact ⟨.inr b,by simp [TripleSystem.coreBag,hb,hp],by simp [TripleSystem.coreBag,hb]⟩
  cases u with
  | inl p =>
    cases v with
    | inl q => exact (show False from h).elim
    | inr b => exact H p b ((D.adj_PB _ _).mp h)
  | inr b =>
    cases v with
    | inl p =>
      obtain ⟨t,hp,hb⟩ := H p b ((D.adj_BP _ _).mp h)
      exact ⟨t,hb,hp⟩
    | inr c => exact (show False from h).elim

open Finset
variable {P B : Type*} [DecidableEq P] [DecidableEq B] [Fintype P]

theorem TripleSystem.leaf_points_in_parent (D : TripleSystem P B) (x y z p : P) (b0 b : B)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx0 : x ∈ D.pts b0) (hy0 : y ∈ D.pts b0) (hz0 : z ∈ D.pts b0)
    (hb : b ≠ b0) (hp : p ∈ D.pts b) :
    Sum.inl p ∈ D.coreBag x y z b0 (.inl (D.branchParent x y b0 b)) := by
  have hex (u v : P) (hne : u ≠ v) (hu : u ∈ D.pts b0) (hv : v ∈ D.pts b0)
      (hu' : u ∈ D.pts b) : v ∉ D.pts b := by
    intro hv'
    exact hb ((D.pairBlock_eq u v hne hu' hv').trans (D.pairBlock_eq u v hne hu hv).symm)
  by_cases hx : x ∈ D.pts b
  · have hy := hex x y hxy hx0 hy0 hx
    have hz := hex x z hxz hx0 hz0 hx
    by_cases h : p = x
    · subst p
      simp [TripleSystem.branchParent,TripleSystem.coreBag,hb,hx]
    · have hpy : p ≠ y := fun H => hy (H ▸ hp)
      have hpz : p ≠ z := fun H => hz (H ▸ hp)
      simp [TripleSystem.branchParent,TripleSystem.coreBag,hb,hx,h,hpz,
        inl_almostAllPoints.mpr ⟨h,hpy⟩]
  · by_cases hy : y ∈ D.pts b
    · have hz := hex y z hyz hy0 hz0 hy
      by_cases h : p = y
      · subst p
        simp [TripleSystem.branchParent,TripleSystem.coreBag,hb,hx,hy]
      · have hpx : p ≠ x := fun H => hx (H ▸ hp)
        have hpz : p ≠ z := fun H => hz (H ▸ hp)
        simp [TripleSystem.branchParent,TripleSystem.coreBag,hb,hx,hy,h,hpz,
          inl_almostAllPoints.mpr ⟨hpx,h⟩]
    · have hpx : p ≠ x := fun H => hx (H ▸ hp)
      have hpy : p ≠ y := fun H => hy (H ▸ hp)
      simp [TripleSystem.branchParent,TripleSystem.coreBag,hb,hx,hy,
        inl_almostAllPoints.mpr ⟨hpx,hpy⟩]

theorem branch_support_connected {V B : Type*} (parent : B → Fin 3)
    (bag : Fin 3 ⊕ B → Finset V) (v : V)
    (hLeaf : ∀ b, v ∈ bag (.inr b) → (∃ t ≠ Sum.inr b, v ∈ bag t) →
      v ∈ bag (.inl (parent b)))
    (hCore : ∀ i j : Fin 3, i ≠ j → v ∈ bag (.inl i) → v ∈ bag (.inl j) → v ∈ bag (.inl 0))
    (a b : {t : Fin 3 ⊕ B // v ∈ bag t}) :
    ((branchTree parent).induce {t | v ∈ bag t}).Reachable a b := by
  classical
  by_cases hab : a.val = b.val
  · have h : a = b := Subtype.ext hab
    subst b
    exact SimpleGraph.Reachable.rfl
  · let Q := (branchTree parent).induce {t | v ∈ bag t}
    have pathToCore (a b : {t : Fin 3 ⊕ B // v ∈ bag t}) (h : a.val ≠ b.val) :
        ∃ (i : Fin 3) (hi : v ∈ bag (.inl i)), Q.Reachable a ⟨.inl i,hi⟩ := by
      obtain ⟨a,ha⟩ := a
      cases a with
      | inl i => exact ⟨i,ha,SimpleGraph.Reachable.rfl⟩
      | inr j =>
        let hc := hLeaf j ha ⟨b.val,Ne.symm h,b.property⟩
        have HE : Q.Adj ⟨.inr j,ha⟩ ⟨.inl (parent j),hc⟩ := rfl
        exact ⟨parent j,hc,HE.reachable⟩
    obtain ⟨i,hi,hai⟩ := pathToCore a b hab
    obtain ⟨j,hj,hbj⟩ := pathToCore b a (Ne.symm hab)
    have Hcore : Q.Reachable ⟨.inl i,hi⟩ ⟨.inl j,hj⟩ := by
      by_cases he : i = j
      · subst j
        exact SimpleGraph.Reachable.rfl
      · have hc := hCore i j he hi hj
        have Hroot (k : Fin 3) (hk : v ∈ bag (.inl k)) : Q.Reachable ⟨.inl 0,hc⟩ ⟨.inl k,hk⟩ := by
          by_cases h : k = 0
          · subst k
            exact SimpleGraph.Reachable.rfl
          · exact (show Q.Adj ⟨.inl 0,hc⟩ ⟨.inl k,hk⟩ from Or.inl ⟨rfl,h⟩).reachable
        exact (Hroot i hi).symm.trans (Hroot j hj)
    exact hai.trans (Hcore.trans hbj.symm)

end KiwiLean.Wave32_6
