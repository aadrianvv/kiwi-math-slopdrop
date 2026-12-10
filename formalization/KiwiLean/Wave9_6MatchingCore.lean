module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Max

/-! Finite matching and component definitions for the three-coloured reduced graph. -/
@[expose] public section
namespace KiwiLean.Wave9_6
open Finset

variable {V : Type*} [DecidableEq V]

/-- None denotes a missing edge. -/
structure ColourGraph (V : Type*) where
  colour : V → V → Option (Fin 3)
  symm : ∀ x y, colour x y=colour y x
  diag : ∀ x, colour x x=none

def ColourGraph.adj (G : ColourGraph V) (c : Fin 3) (x y : V) : Prop :=
  G.colour x y=some c

instance ColourGraph.adjDecidable (G : ColourGraph V) (c : Fin 3) :
    DecidableRel (G.adj c) := fun _ _ => inferInstanceAs (Decidable (_ = _))

/-- The missing neighbours of a vertex, excluding the vertex itself. -/
def ColourGraph.missing [Fintype V] (G : ColourGraph V) (x : V) : Finset V :=
  univ.filter fun y => y≠x ∧ G.colour x y=none

def ColourGraph.HasMissingBound [Fintype V] (G : ColourGraph V) (b : ℕ) : Prop :=
  ∀ x, (G.missing x).card≤b

/-- A monochromatic component, identified by one of its vertices. -/
structure ColourComponent (V : Type*) where
  c : Fin 3
  root : V

def ColourComponent.carrier (G : ColourGraph V) (C : ColourComponent V) : Set V :=
  {x | Relation.ReflTransGen (G.adj C.c) C.root x}

def ColourComponent.rel (G : ColourGraph V) (C : ColourComponent V) (x y : V) : Prop :=
  x∈C.carrier G ∧ G.adj C.c x y

def Bipartite (E : V → V → Prop) : Prop :=
  ∃ p : V → Bool, ∀ ⦃x y⦄, E x y → p x≠p y

def componentUnion (G : ColourGraph V) (C D : ColourComponent V) (x y : V) : Prop :=
  C.rel G x y ∨ D.rel G x y

/-- A component, or an intersecting two-colour pair of components, is
eligible when its edge relation has no bipartition. -/
def EligiblePair (G : ColourGraph V) (C D : ColourComponent V) : Prop :=
  (C.c≠D.c ∨ C=D) ∧ (C.carrier G ∩ D.carrier G).Nonempty ∧ ¬Bipartite (componentUnion G C D)

def ends (e : V×V) : Finset V := {e.1,e.2}

def used (M : Finset (V×V)) : Finset V := M.biUnion ends

/-- An ordinary matching represented by a finite collection of directed
representatives of its undirected edges. -/
def IsMatching (E : V → V → Prop) (M : Finset (V×V)) : Prop :=
  (∀ e∈M, E e.1 e.2 ∧ e.1≠e.2) ∧
    ((M : Finset (V×V)) : Set (V×V)).PairwiseDisjoint ends

def IsMaximumOn (E : V → V → Prop) (S : Finset V) (M : Finset (V×V)) : Prop :=
  IsMatching E M ∧ used M⊆S ∧
    ∀ N : Finset (V×V), IsMatching E N → used N⊆S → N.card≤M.card

theorem IsMatching.mono {E F : V → V → Prop} {M : Finset (V×V)}
    (h : IsMatching E M) (hle : ∀ ⦃x y⦄, E x y → F x y) : IsMatching F M :=
  ⟨fun _ he => ⟨hle (h.1 _ he).1,(h.1 _ he).2⟩,h.2⟩

theorem IsMatching.card_used {E : V → V → Prop} {M : Finset (V×V)}
    (h : IsMatching E M) : (used M).card=2*M.card := by
  rw [used,card_biUnion h.2,sum_const_nat (fun e he => show (ends e).card=2 from card_pair (h.1 e he).2),Nat.mul_comm]

theorem IsMatching.subset {E : V → V → Prop} {M N : Finset (V×V)}
    (h : IsMatching E M) (hsub : N⊆M) : IsMatching E N := by
  exact ⟨fun _ hn => h.1 _ (hsub hn),fun _ he _ hf hne => h.2 (hsub he) (hsub hf) hne⟩

theorem used_mono {M N : Finset (V×V)} (h : M⊆N) : used M⊆used N :=
  fun _ hx => by
    obtain ⟨e,he,hev⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨e,h he,hev⟩

theorem IsMatching.union {E : V → V → Prop} {M N : Finset (V×V)}
    (hm : IsMatching E M) (hn : IsMatching E N) (hd : Disjoint (used M) (used N)) :
    IsMatching E (M∪N) ∧ (M∪N).card=M.card+N.card := by
  have mem_ends (M' : Finset (V×V)) {e : V×V} (he : e∈M') : ends e ⊆ used M' :=
    fun _ hx => mem_biUnion.mpr ⟨e,he,hx⟩
  have hdis : Disjoint M N := by
    refine disjoint_left.mpr fun e him hin => ?_
    have he : e.1∈ends e := by simp [ends]
    exact disjoint_left.mp hd (mem_ends M him he) (mem_ends N hin he)
  refine ⟨⟨?_,?_⟩,card_union_of_disjoint hdis⟩
  · intro e he
    rcases mem_union.mp he with he | he
    · exact hm.1 _ he
    · exact hn.1 _ he
  · intro e he f hf hef
    rcases mem_union.mp he with hme | hne <;> rcases mem_union.mp hf with hmf | hnf
    · exact hm.2 hme hmf hef
    · exact hd.mono (mem_ends M hme) (mem_ends N hnf)
    · exact hd.symm.mono (mem_ends N hne) (mem_ends M hmf)
    · exact hn.2 hne hnf hef

/-- Choose a maximum matching on any finite vertex set. -/
theorem exists_maximum_on [Fintype V] (E : V→V→Prop) (S : Finset V) :
    ∃ M, IsMaximumOn E S M := by
  classical
  let F := (univ : Finset (V×V)).powerset.filter fun M => IsMatching E M ∧ used M⊆S
  have hf : F.Nonempty := ⟨∅,mem_filter.mpr ⟨by simp, by simp [IsMatching,used]⟩⟩
  obtain ⟨M,hM,hmax⟩ := F.exists_max_image card hf
  exact ⟨M,(mem_filter.mp hM).2.1,(mem_filter.mp hM).2.2,
    fun N hn hs => hmax N (mem_filter.mpr ⟨by simp,hn,hs⟩)⟩

/-- Two unmatched vertices of a maximum matching have no edge between them. -/
theorem IsMaximumOn.unmatched_independent {E : V→V→Prop} {S : Finset V}
    {M : Finset (V×V)} (h : IsMaximumOn E S M) {x y : V}
    (hx : x∈S \ used M) (hy : y∈S \ used M) (hne : x≠y) : ¬E x y := by
  intro he
  let N : Finset (V×V) := {(x,y)}
  have hn : IsMatching E N := by
    constructor
    · intro e h
      have hh : e=(x,y) := mem_singleton.mp h
      subst e
      exact ⟨he,hne⟩
    · intro e he f hf h
      have h₁ : e=(x,y) := mem_singleton.mp he
      have h₂ : f=(x,y) := mem_singleton.mp hf
      exact (h (h₁.trans h₂.symm)).elim
  have hu : used N={x,y} := by simp [used,N,ends]
  have hd : Disjoint (used M) (used N) := by
    rw [hu,disjoint_left]
    intro z hz hm
    have hz' : z=x ∨ z=y := by simpa using hm
    rcases hz' with rfl | rfl
    · exact (mem_sdiff.mp hx).2 hz
    · exact (mem_sdiff.mp hy).2 hz
  have ht : used (M∪N) ⊆ S := by
    intro z hz
    obtain ⟨e,hel,hz⟩ := mem_biUnion.mp hz
    rcases mem_union.mp hel with hem | hen
    · exact h.2.1 (mem_biUnion.mpr ⟨e,hem,hz⟩)
    · have hmem : z∈used N := mem_biUnion.mpr ⟨e,hen,hz⟩
      rw [hu] at hmem
      have hmem' : z=x ∨ z=y := by simpa using hmem
      rcases hmem' with rfl | rfl
      · exact (mem_sdiff.mp hx).1
      · exact (mem_sdiff.mp hy).1
  obtain ⟨hm,hc⟩ := h.1.union hn hd
  have hc' := h.2.2 _ hm ht
  rw [hc] at hc'
  simp only [N,card_singleton] at hc'
  omega

/-- If all present edges in a region are allowed, the matching there
loses at most b+1 vertices to the degree bound on missing edges. -/
theorem dense_clique_matching [Fintype V] (G : ColourGraph V) {b : ℕ}
    (hb : G.HasMissingBound b) (E : V→V→Prop) (S : Finset V)
    (hE : ∀ x∈S, ∀ y∈S, x≠y → G.colour x y≠none → E x y) :
    ∃ M : Finset (V×V), IsMatching E M ∧ used M⊆S ∧ S.card≤2*M.card+b+1 := by
  obtain ⟨M,hM⟩ := exists_maximum_on E S
  refine ⟨M,hM.1,hM.2.1,?_⟩
  have ht := card_sdiff_add_card_eq_card hM.2.1
  rw [hM.1.card_used] at ht
  by_cases h : (S \ used M).Nonempty
  · obtain ⟨x,hx⟩ := h
    have hin : (S \ used M).erase x ⊆ G.missing x := by
      intro y hy
      obtain ⟨hne,hyu⟩ := mem_erase.mp hy
      apply mem_filter.mpr
      refine ⟨mem_univ _,hne,?_⟩
      by_contra hp
      exact hM.unmatched_independent hx hyu hne.symm
        (hE x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hyu).1 hne.symm hp)
    have hle := (card_le_card hin).trans (hb x)
    have he := card_erase_add_one hx
    omega
  · have h' := not_nonempty_iff_eq_empty.mp h
    rw [h',card_empty] at ht
    omega


theorem used_union (M N : Finset (V×V)) : used (M∪N)=used M∪used N := by
  rw [used,union_biUnion]
  rfl

theorem left_mem_used {M : Finset (V×V)} {e : V×V} (he : e∈M) : e.1∈used M :=
  mem_biUnion.mpr ⟨e,he,by simp [ends]⟩

theorem right_mem_used {M : Finset (V×V)} {e : V×V} (he : e∈M) : e.2∈used M :=
  mem_biUnion.mpr ⟨e,he,by simp [ends]⟩

theorem IsMatching.fst_injective {E : V→V→Prop} {M : Finset (V×V)} (h : IsMatching E M) :
    Set.InjOn Prod.fst (M : Set (V×V)) := by
  intro e he f hf heq
  by_contra hn
  have hd := h.2 he hf hn
  have he' : e.1∈ends e := by simp [ends]
  have hf' : e.1∈ends f := by rw [heq]; simp [ends]
  exact disjoint_left.mp hd he' hf'

theorem IsMatching.snd_injective {E : V→V→Prop} {M : Finset (V×V)} (h : IsMatching E M) :
    Set.InjOn Prod.snd (M : Set (V×V)) := by
  intro e he f hf heq
  by_contra hn
  have hd := h.2 he hf hn
  have he' : e.2∈ends e := by simp [ends]
  have hf' : e.2∈ends f := by rw [heq]; simp [ends]
  exact disjoint_left.mp hd he' hf'

theorem IsMatching.card_used_inter_join {E : V→V→Prop} {M : Finset (V×V)} {A B : Finset V}
    (h : IsMatching E M) (hd : Disjoint A B)
    (hj : ∀ e∈M, e.1∈A ∧ e.2∈B) :
    (used M ∩ A).card=M.card ∧ (used M ∩ B).card=M.card := by
  have ha : used M∩A = M.image Prod.fst := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,ha⟩ := mem_inter.mp hz
      obtain ⟨e,he,hm⟩ := mem_biUnion.mp hz
      rcases (show z=e.1 ∨ z=e.2 from by simpa [ends] using hm) with rfl | h
      · exact mem_image_of_mem _ he
      · exact (disjoint_left.mp hd (h ▸ ha) (hj e he).2).elim
    · intro hz
      obtain ⟨e,he,rfl⟩ := mem_image.mp hz
      exact mem_inter.mpr ⟨left_mem_used he,(hj e he).1⟩
  have hb : used M∩B = M.image Prod.snd := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,hb⟩ := mem_inter.mp hz
      obtain ⟨e,he,hm⟩ := mem_biUnion.mp hz
      rcases (show z=e.1 ∨ z=e.2 from by simpa [ends] using hm) with h | rfl
      · exact (disjoint_left.mp hd (hj e he).1 (h ▸ hb)).elim
      · exact mem_image_of_mem _ he
    · intro hz
      obtain ⟨e,he,rfl⟩ := mem_image.mp hz
      exact mem_inter.mpr ⟨right_mem_used he,(hj e he).2⟩
  rw [ha,hb,card_image_of_injOn h.fst_injective,card_image_of_injOn h.snd_injective]
  exact ⟨rfl,rfl⟩

/-- A dense join has a cross-matching covering all but at most b
vertices on its smaller side. -/
theorem dense_join_matching [Fintype V] (G : ColourGraph V) {b : ℕ}
    (hb : G.HasMissingBound b) (E : V→V→Prop) (A B : Finset V) (hd : Disjoint A B)
    (hE : ∀ x∈A, ∀ y∈B, G.colour x y≠none → E x y) :
    ∃ M : Finset (V×V), IsMatching E M ∧
      (∀ e∈M, e.1∈A ∧ e.2∈B) ∧ used M⊆A∪B ∧
      min A.card B.card≤M.card+b := by
  let R (x y : V) := x∈A ∧ y∈B ∧ E x y
  obtain ⟨M,hM⟩ := exists_maximum_on R (A∪B)
  have hij (e : V×V) (he : e∈M) : e.1∈A ∧ e.2∈B :=
    ⟨(hM.1.1 e he).1.1,(hM.1.1 e he).1.2.1⟩
  refine ⟨M,hM.1.mono (fun _ _ h => h.2.2),hij,hM.2.1,?_⟩
  obtain ⟨ha,hb'⟩ := hM.1.card_used_inter_join hd hij
  have hA : (A \ used M).card+M.card=A.card := by
    rw [card_sdiff,ha]
    have hle : M.card≤A.card := ha ▸ card_le_card inter_subset_right
    omega
  have hB : (B \ used M).card+M.card=B.card := by
    rw [card_sdiff,hb']
    have hle : M.card≤B.card := hb' ▸ card_le_card inter_subset_right
    omega
  by_cases h : (B \ used M).Nonempty
  · obtain ⟨y,hy⟩ := h
    have hr : A \ used M ⊆ G.missing y := by
      intro x hx
      obtain ⟨hxA,hxM⟩ := mem_sdiff.mp hx
      obtain ⟨hyB,hyM⟩ := mem_sdiff.mp hy
      have hne : x≠y := fun e => disjoint_left.mp hd (e ▸ hxA) hyB
      apply mem_filter.mpr
      refine ⟨mem_univ _,hne,?_⟩
      by_contra hp
      have hp' : G.colour x y≠none := by rwa [G.symm]
      exact hM.unmatched_independent (mem_sdiff.mpr ⟨mem_union_left _ hxA,hxM⟩)
        (mem_sdiff.mpr ⟨mem_union_right _ hyB,hyM⟩) hne
        ⟨hxA,hyB,hE x hxA y hyB hp'⟩
    have hh := (card_le_card hr).trans (hb y)
    omega
  · have he := not_nonempty_iff_eq_empty.mp h
    rw [he,card_empty] at hB
    omega

#print axioms dense_join_matching

#print axioms dense_clique_matching
end KiwiLean.Wave9_6
