module

public import KiwiLean.Wave9_6MatchingCore

/-! Connected components, bipartitions, and dense regions of the reduced graph. -/
@[expose] public section
namespace KiwiLean.Wave9_6
open Finset Relation
noncomputable section
variable {V : Type*} [DecidableEq V] {G : ColourGraph V}

omit [DecidableEq V] in
theorem ColourGraph.adj_symm {c : Fin 3} {x y : V} (h : G.adj c x y) : G.adj c y x := by
  simpa only [ColourGraph.adj,G.symm y x] using h

omit [DecidableEq V] in
theorem ColourGraph.adj_ne {c : Fin 3} {x y : V} (h : G.adj c x y) : x≠y := by
  rintro rfl
  simp [ColourGraph.adj,G.diag] at h

omit [DecidableEq V] in
theorem reach_reverse {c : Fin 3} {x y : V} (h : ReflTransGen (G.adj c) x y) :
    ReflTransGen (G.adj c) y x := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail h e ih => exact (ReflTransGen.single (G.adj_symm e)).trans ih

omit [DecidableEq V] in
theorem ColourComponent.root_mem (C : ColourComponent V) : C.root∈C.carrier G :=
  ReflTransGen.refl

omit [DecidableEq V] in
theorem ColourComponent.mem_of_adj {C : ColourComponent V} {x y : V}
    (hx : x∈C.carrier G) (hxy : G.adj C.c x y) : y∈C.carrier G :=
  ReflTransGen.tail hx hxy

omit [DecidableEq V] in
theorem ColourComponent.same_carrier {C D : ColourComponent V}
    (hcd : C.c=D.c) {x : V} (hx : x∈C.carrier G) (hy : x∈D.carrier G) :
    C.carrier G = D.carrier G := by
  have p : ReflTransGen (G.adj D.c) D.root C.root :=
    (show ReflTransGen (G.adj D.c) D.root x from hy).trans
      (hcd ▸ reach_reverse (show ReflTransGen (G.adj C.c) C.root x from hx))
  ext z
  constructor
  · intro hz
    exact p.trans (hcd ▸ (show ReflTransGen (G.adj C.c) C.root z from hz))
  · intro hz
    change ReflTransGen (G.adj C.c) C.root z
    rw [hcd]
    exact (reach_reverse p).trans hz

/-- Finite region inside a monochromatic component. -/
def ColourComponent.on (G : ColourGraph V) (C : ColourComponent V) (S : Finset V) : Finset V := by
  classical
  exact S.filter fun x => x∈C.carrier G

omit [DecidableEq V] in
theorem ColourComponent.mem_on {C : ColourComponent V} {S : Finset V} {x : V} :
    x∈C.on G S ↔ x∈S ∧ x∈C.carrier G := by simp [ColourComponent.on]

omit [DecidableEq V] in
theorem eligible_of_nonbipartite_left {C D : ColourComponent V}
    (hc : C.c≠D.c ∨ C=D) (hv : (C.carrier G ∩ D.carrier G).Nonempty)
    (hn : ¬Bipartite (C.rel G)) : EligiblePair G C D := by
  refine ⟨hc,hv,?_⟩
  rintro ⟨p,hp⟩
  exact hn ⟨p,fun {_ _} h => hp (Or.inl h)⟩

omit [DecidableEq V] in
theorem eligible_of_nonbipartite_right {C D : ColourComponent V}
    (hc : C.c≠D.c ∨ C=D) (hv : (C.carrier G ∩ D.carrier G).Nonempty)
    (hn : ¬Bipartite (D.rel G)) : EligiblePair G C D := by
  refine ⟨hc,hv,?_⟩
  rintro ⟨p,hp⟩
  exact hn ⟨p,fun {_ _} h => hp (Or.inr h)⟩

omit [DecidableEq V] in
theorem eligible_single {C : ColourComponent V} (hn : ¬Bipartite (C.rel G)) :
    EligiblePair G C C :=
  eligible_of_nonbipartite_left (Or.inr rfl) ⟨C.root,C.root_mem,C.root_mem⟩ hn

omit [DecidableEq V] in
private theorem agree_along_reach (C : ColourComponent V) (p q : V → Bool)
    (hp : ∀ ⦃x y⦄, C.rel G x y → p x≠p y)
    (hq : ∀ ⦃x y⦄, C.rel G x y → q x≠q y)
    {x : V} (hx : x∈C.carrier G) : (p x=q x ↔ p C.root=q C.root) := by
  change ReflTransGen (G.adj C.c) C.root x at hx
  induction hx with
  | refl => rfl
  | @tail u v h he ih =>
    have hP := hp ⟨h,he⟩
    have hQ := hq ⟨h,he⟩
    have flip_eq (a b c d : Bool) (hab : a≠b) (hcd : c≠d) :
        (b=d) ↔ a=c := by cases a <;> cases b <;> cases c <;> cases d <;> simp_all
    exact (flip_eq _ _ _ _ hP hQ).trans ih

omit [DecidableEq V] in
/-- An edge of the second colour connecting equal-side vertices of a genuine
bipartition of the first component certifies that their union is eligible. -/
theorem eligible_of_parity_edge {C D : ColourComponent V}
    (hc : C.c≠D.c) (p : V→Bool) (hp : ∀ ⦃x y⦄, C.rel G x y → p x≠p y)
    {x y : V} (hx : x∈C.carrier G) (hy : y∈C.carrier G)
    (hd : D.rel G x y) (he : p x=p y) : EligiblePair G C D := by
  refine ⟨Or.inl hc,⟨x,hx,hd.1⟩,?_⟩
  rintro ⟨q,hq⟩
  have hqx := agree_along_reach C p q hp (fun {_ _} h => hq (Or.inl h)) hx
  have hqy := agree_along_reach C p q hp (fun {_ _} h => hq (Or.inl h)) hy
  rw [← he] at hqy
  have hagree : (p x=q x) ↔ (p x=q y) := hqx.trans hqy.symm
  have hb (a b c : Bool) (he : (a=b) ↔ a=c) : b=c := by
    cases a <;> cases b <;> cases c <;> simp_all
  exact hq (Or.inr hd) (hb _ _ _ hagree)

variable [Fintype V]

/-- Two vertices have a common present neighbour in any set larger than
the sum of their two missing-neighbour bounds plus the two vertices. -/
theorem exists_common_present (G : ColourGraph V) {b : ℕ} (hb : G.HasMissingBound b)
    (x y : V) (S : Finset V) (hs : 2*b+2<S.card) :
    ∃ z∈S, G.colour x z≠none ∧ G.colour y z≠none := by
  by_contra hn
  have hsub : S⊆G.missing x ∪ G.missing y ∪ {x,y} := by
    intro z hz
    by_cases hzx : z=x
    · simp [hzx]
    by_cases hzy : z=y
    · simp [hzy]
    by_cases hxc : G.colour x z=none
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hzx,hxc⟩))
    by_cases hyc : G.colour y z=none
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hzy,hyc⟩))
    exact (hn ⟨z,hz,hxc,hyc⟩).elim
  have hu := card_le_card hsub
  have ha := card_union_le (G.missing x) (G.missing y)
  have hc := card_union_le (G.missing x ∪ G.missing y) ({x,y}:Finset V)
  have hp : ({x,y}:Finset V).card≤2 := by
    have h := card_insert_le x ({y}:Finset V)
    simpa using h
  have h₁ := hb x
  have h₂ := hb y
  omega

/-- A sufficiently large monochromatic near-clique is in one component, which
contains a triangle and is therefore nonbipartite. -/
theorem dense_clique_component (G : ColourGraph V) {b : ℕ} (hb : G.HasMissingBound b)
    (c : Fin 3) (S : Finset V) (hs : 2*b+2<S.card)
    (hE : ∀ x∈S, ∀ y∈S, G.colour x y≠none → G.adj c x y) :
    ∃ C : ColourComponent V, C.c=c ∧ (∀ x∈S, x∈C.carrier G) ∧
      ¬Bipartite (C.rel G) := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<S.card)
  let C : ColourComponent V := ⟨c,x⟩
  have hsC (y : V) (hy : y∈S) : y∈C.carrier G := by
    obtain ⟨z,hz,hxz,hyz⟩ := exists_common_present G hb x y S hs
    exact (C.mem_of_adj C.root_mem (hE x hx z hz hxz)).tail
      (G.adj_symm (hE y hy z hz hyz))
  refine ⟨C,rfl,hsC,?_⟩
  rintro ⟨p,hp⟩
  obtain ⟨y,hy,hxy,-⟩ := exists_common_present G hb x x S hs
  obtain ⟨z,hz,hxz,hyz⟩ := exists_common_present G hb x y S hs
  have hxy' := hp (show C.rel G x y from ⟨hsC x hx,hE x hx y hy hxy⟩)
  have hxz' := hp (show C.rel G x z from ⟨hsC x hx,hE x hx z hz hxz⟩)
  have hyz' := hp (show C.rel G y z from ⟨hsC y hy,hE y hy z hz hyz⟩)
  have hn (a b c : Bool) (hab : a≠b) (hac : a≠c) (hbc : b≠c) : False := by
    cases a <;> cases b <;> cases c <;> simp_all
  exact hn _ _ _ hxy' hxz' hyz'

/-- A dense monochromatic join of two large sides belongs to one component. -/
theorem dense_join_component (G : ColourGraph V) {b : ℕ} (hb : G.HasMissingBound b)
    (c : Fin 3) (A B : Finset V) (ha : 2*b+2<A.card) (hB : 2*b+2<B.card)
    (hE : ∀ x∈A, ∀ y∈B, G.colour x y≠none → G.adj c x y) :
    ∃ C : ColourComponent V, C.c=c ∧ ∀ x∈A∪B, x∈C.carrier G := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<A.card)
  let C : ColourComponent V := ⟨c,x⟩
  have hc (y : V) (hy : y∈A) : y∈C.carrier G := by
    obtain ⟨z,hz,hxz,hyz⟩ := exists_common_present G hb x y B hB
    exact (C.mem_of_adj C.root_mem (hE x hx z hz hxz)).tail
      (G.adj_symm (hE y hy z hz hyz))
  refine ⟨C,rfl,fun y hy => ?_⟩
  rcases mem_union.mp hy with hya | hyb
  · exact hc y hya
  · obtain ⟨z,hz,hyz,-⟩ := exists_common_present G hb y y A ha
    exact C.mem_of_adj (hc z hz) (hE z hz y hyb (by rwa [G.symm]))

#print axioms eligible_of_parity_edge
#print axioms dense_clique_component
#print axioms dense_join_component
end
end KiwiLean.Wave9_6
