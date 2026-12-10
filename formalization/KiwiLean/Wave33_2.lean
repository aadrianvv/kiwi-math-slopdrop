import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Finset.Sum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic


/-! # Wave 33.2: a regular irreducible CIS graph which is not vertex-transitive

The graph is the concrete R[Q₄ ⊔ Q₅] of the repository proof for Question 6.3
of Dobson–Hujdurović–Milanič–Verret. In Qₛ the vertex (i,x,y) has code 4i+2x+y.
A Python clique search supplied candidate lists for the three small factors.
Lean checks their extension property, sizes and intersections. A common-neighbor
count distinguishes two vertices in the product without computing its automorphism group.
-/

namespace KiwiLean.Wave33_2
open Finset SimpleGraph

variable {V W : Type*}

/-- A maximal clique is exactly its set of common closed neighbors. -/
def Fixed (G : SimpleGraph V) (s : Finset V) :=
  ∀ x, x ∈ s ↔ ∀ y ∈ s, x = y ∨ G.Adj x y

private theorem fixed_iff (G : SimpleGraph V) (s : Finset V) :
    Fixed G s ↔ Maximal G.IsClique (s : Set V) := by
  classical
  rw [isMaximalClique_iff]
  constructor
  · intro h
    refine ⟨fun x hx y hy hne => ((h x).mp hx y hy).resolve_left hne, ?_⟩
    intro t ht hst x hx
    exact (h x).mpr fun y hy => or_iff_not_imp_left.mpr fun hne => ht hx (hst hy) hne
  · rintro ⟨hc, hm⟩ x
    constructor
    · intro hx y hy
      exact or_iff_not_imp_left.mpr fun hne => hc hx hy hne
    · intro hx
      apply hm (insert x (s : Set V)) _ (Set.subset_insert _ _) (Set.mem_insert _ _)
      rw [SimpleGraph.isClique_insert]
      exact ⟨hc, fun y hy hne => (hx y hy).resolve_left hne⟩

/-- CIS and the two uniform maximal-set sizes in a finite graph. -/
structure Profile (G : SimpleGraph V) (c a : ℕ) : Prop where
  clique : ∀ s, Fixed G s → s.card = c
  stable : ∀ s, Fixed Gᶜ s → s.card = a
  meet : ∀ s t, Fixed G s → Fixed Gᶜ t → ∃ x, x ∈ s ∧ x ∈ t

/-- Lexicographic product, with the first coordinate indexing the fibers. -/
def lex (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∨ x.1 = y.1 ∧ H.Adj x.2 y.2
  symm := ⟨by rintro x y (h | ⟨e,h⟩); exact Or.inl h.symm; exact Or.inr ⟨e.symm,h.symm⟩⟩
  loopless := ⟨by simp⟩

instance (G : SimpleGraph V) (H : SimpleGraph W) [DecidableEq V]
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (lex G H).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∧ _))

private lemma lex_compl (G : SimpleGraph V) (H : SimpleGraph W) :
    (lex G H)ᶜ = lex Gᶜ Hᶜ := by
  ext ⟨a,u⟩ ⟨b,v⟩
  change (_ ≠ _ ∧ ¬ (G.Adj a b ∨ a = b ∧ H.Adj u v)) ↔
    (a ≠ b ∧ ¬ G.Adj a b) ∨ a = b ∧ u ≠ v ∧ _
  grind [SimpleGraph.irrefl]

private def fiber [Fintype W] (s : Finset (V × W)) (b : V) [DecidableEq (V × W)] :=
  univ.filter fun u => (b,u) ∈ s

private theorem projected [DecidableEq V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    {s : Finset (V × W)} (hs : Fixed (lex G H) s) : Fixed G (s.image Prod.fst) := by
  classical
  intro b
  constructor
  · intro hb c hc
    obtain ⟨⟨_,u⟩,hu,rfl⟩ := mem_image.mp hb
    obtain ⟨⟨_,v⟩,hv,rfl⟩ := mem_image.mp hc
    have := (hs _).mp hu _ hv
    change _ = _ ∨ G.Adj _ _ ∨ _ = _ ∧ H.Adj _ _ at this
    grind
  · intro h
    by_contra hn
    let u := Classical.arbitrary W
    have hbu : (b,u) ∈ s := (hs _).mpr fun ⟨c,v⟩ hv => by
      have hc := mem_image_of_mem Prod.fst hv
      have hbc : b ≠ c := fun he => hn (he ▸ hc)
      exact Or.inr (Or.inl ((h c hc).resolve_left hbc))
    exact hn (mem_image_of_mem Prod.fst hbu)

private theorem fiber_fixed [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {s : Finset (V × W)}
    (hs : Fixed (lex G H) s) {b : V} (hb : b ∈ s.image Prod.fst) :
    Fixed H (fiber s b) := by
  intro u
  simp only [fiber, mem_filter, mem_univ, true_and]
  constructor
  · intro hu v hv
    have hh := (hs _).mp hu _ hv
    change _ = _ ∨ G.Adj b b ∨ b = b ∧ H.Adj u v at hh
    simpa using hh
  · intro h
    obtain ⟨⟨d,w⟩,hw,rfl⟩ := mem_image.mp hb
    apply (hs _).mpr
    rintro ⟨c,v⟩ hv
    by_cases he : d = c
    · subst c
      rcases h v hv with rfl | ha
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨rfl,ha⟩)
    · have hh := (hs _).mp hw _ hv
      change _ = _ ∨ G.Adj _ c ∨ _ = c ∧ _ at hh
      exact Or.inr (Or.inl (by grind))

private theorem lex_size [Fintype W] [Nonempty W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {c d : ℕ}
    (hc : ∀ s, Fixed G s → s.card = c) (hd : ∀ s, Fixed H s → s.card = d)
    {s : Finset (V × W)} (hs : Fixed (lex G H) s) : s.card = c*d := by
  rw [card_eq_sum_card_image Prod.fst s]
  have eqCard (b : V) (hb : b ∈ s.image Prod.fst) :
      (s.filter fun x => x.1 = b).card = d := by
    have he : s.filter (fun x => x.1 = b) = (fiber s b).image (Prod.mk b) := by
      ext ⟨c,u⟩
      simp [fiber]
      grind
    rw [he, card_image_of_injective _ (Prod.mk_right_injective b)]
    exact hd _ (fiber_fixed hs hb)
  rw [sum_congr rfl eqCard, sum_const, hc _ (projected hs), smul_eq_mul]

private theorem lex_profile [Fintype W] [Nonempty W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {c a d b : ℕ}
    (hg : Profile G c a) (hh : Profile H d b) : Profile (lex G H) (c*d) (a*b) where
  clique _ hs := lex_size hg.clique hh.clique hs
  stable _ ht := lex_size hg.stable hh.stable (lex_compl G H ▸ ht)
  meet s t hs ht := by
    rw [lex_compl] at ht
    obtain ⟨i, hi, hj⟩ := hg.meet _ _ (projected hs) (projected ht)
    obtain ⟨v, hv, hw⟩ := hh.meet _ _ (fiber_fixed hs hi) (fiber_fixed ht hj)
    exact ⟨(i,v), (mem_filter.mp hv).2, (mem_filter.mp hw).2⟩

private lemma sum_stable {G : SimpleGraph V} {H : SimpleGraph W} {s : Finset (V ⊕ W)}
    (h : Fixed (G ⊕g H)ᶜ s) : Fixed Gᶜ s.toLeft ∧ Fixed Hᶜ s.toRight := by
  simp only [Fixed, Sum.forall, mem_toLeft, mem_toRight, compl_adj, sum_adj,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true,
    and_self, or_true, implies_true, and_true, true_and, ne_eq] at *
  exact h

private lemma sum_clique {G : SimpleGraph V} {H : SimpleGraph W} {s : Finset (V ⊕ W)}
    (h : Fixed (G ⊕g H) s) :
    (Fixed G s.toLeft ∧ s.toRight = ∅) ∨ (Fixed H s.toRight ∧ s.toLeft = ∅) := by
  classical
  by_cases hr : s.toRight = ∅
  · left
    refine ⟨?_,hr⟩
    intro x
    simpa [Sum.forall, ← mem_toRight, hr] using h (.inl x)
  · right
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr hr
    have hl : s.toLeft = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hh := (h (.inl x)).mp (mem_toLeft.mp hx) (.inr y) (mem_toRight.mp hy)
      simp at hh
    refine ⟨?_,hl⟩
    intro x
    simpa [Sum.forall, ← mem_toLeft, hl] using h (.inr x)

private theorem sum_profile {G : SimpleGraph V} {H : SimpleGraph W} {c a b : ℕ}
    (hg : Profile G c a) (hh : Profile H c b) : Profile (G ⊕g H) c (a+b) where
  clique s hs := by
    rw [← s.card_toLeft_add_card_toRight]
    rcases sum_clique hs with ⟨h,e⟩ | ⟨h,e⟩
    · simp [e,hg.clique _ h]
    · simp [e,hh.clique _ h]
  stable s hs := by
    obtain ⟨l,r⟩ := sum_stable hs
    rw [← s.card_toLeft_add_card_toRight,hg.stable _ l,hh.stable _ r]
  meet s t hs ht := by
    obtain ⟨l,r⟩ := sum_stable ht
    rcases sum_clique hs with ⟨h,_⟩ | ⟨h,_⟩
    · obtain ⟨x,hx,hy⟩ := hg.meet _ _ h l
      exact ⟨.inl x,mem_toLeft.mp hx,mem_toLeft.mp hy⟩
    · obtain ⟨x,hx,hy⟩ := hh.meet _ _ h r
      exact ⟨.inr x,mem_toRight.mp hx,mem_toRight.mp hy⟩

/-- A finite certificate that every clique fits into a listed clique: after
adding a vertex, retain all its neighbors in the old list member. -/
private def Covers (G : SimpleGraph V) (cs : List (Finset V)) : Prop :=
  cs ≠ [] ∧
  (∀ t ∈ cs, ∀ x ∈ t, ∀ y ∈ t, x = y ∨ G.Adj x y) ∧
  ∀ t ∈ cs, ∀ x, ∃ u ∈ cs, x ∈ u ∧ ∀ y ∈ t, G.Adj x y → y ∈ u

private lemma in_certificate [DecidableEq V] {G : SimpleGraph V} {cs : List (Finset V)}
    (hc : Covers G cs) {s : Finset V} (hs : Fixed G s) : s ∈ cs := by
  have extend (p : Finset V) (hp : p ⊆ s) : ∃ t ∈ cs, p ⊆ t := by
    induction p using Finset.induction_on with
    | empty =>
      obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ hc.1
      exact ⟨t,ht,empty_subset _⟩
    | @insert x p hx ih =>
      obtain ⟨t,ht,hpt⟩ := ih ((subset_insert _ _).trans hp)
      obtain ⟨u,hu,hx',hrest⟩ := hc.2.2 t ht x
      refine ⟨u,hu,insert_subset hx' fun y hy => hrest y (hpt hy) ?_⟩
      have hxy := (hs x).mp (hp (mem_insert_self _ _)) y (hp (mem_insert_of_mem hy))
      exact hxy.resolve_left fun h => hx (h ▸ hy)
  obtain ⟨t,ht,hst⟩ := extend s Subset.rfl
  have hts : t ⊆ s := fun x hx => (hs x).mpr fun y hy => hc.2.1 t ht x hx y (hst hy)
  exact (Subset.antisymm hst hts) ▸ ht

private theorem certified [DecidableEq V] {G : SimpleGraph V} {cs ss : List (Finset V)} {c a}
    (hc : Covers G cs) (hs : Covers Gᶜ ss)
    (sizes : (∀ t ∈ cs, t.card = c) ∧ (∀ t ∈ ss, t.card = a))
    (cross : ∀ t ∈ cs, ∀ u ∈ ss, ∃ x ∈ t, x ∈ u) : Profile G c a where
  clique t ht := sizes.1 t (in_certificate hc ht)
  stable t ht := sizes.2 t (in_certificate hs ht)
  meet t u ht hu := cross t (in_certificate hc ht) u (in_certificate hs hu)

private def graphOf {n : ℕ} (p : Fin n → Fin n → Bool) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (p i j ∨ p j i)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by simp⟩

private instance {n} (p : Fin n → Fin n → Bool) : DecidableRel (graphOf p).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

private abbrev rook := graphOf (n := 9) fun i j => i.val / 3 == j.val / 3 || i.val % 3 == j.val % 3
private abbrev layerGraph (s : ℕ) := graphOf (n := 4*s) fun i j =>
  i.val / 4 == j.val / 4 ||
  ((i.val / 4 + 1) % s == j.val / 4 && i.val % 2 == j.val / 2 % 2)

attribute [local instance 3000] List.decidableBAll List.decidableBEx Finset.decidableDforallFinset

private def rookC : List (Finset (Fin 9)) := [
  {0,1,2},
  {0,3,6},
  {1,4,7},
  {2,5,8},
  {3,4,5},
  {6,7,8}]

private def rookS : List (Finset (Fin 9)) := [
  {0,4,8},
  {0,5,7},
  {1,3,8},
  {1,5,6},
  {2,3,7},
  {2,4,6}]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rook_profile : Profile rook 3 3 := by
  apply certified (cs := rookC) (ss := rookS)
  all_goals try unfold Covers
  all_goals decide +kernel

private def fourC : List (Finset (Fin 16)) := [
  {0,1,2,3},
  {0,1,12,14},
  {0,2,4,5},
  {1,3,6,7},
  {2,3,13,15},
  {4,5,6,7},
  {4,6,8,9},
  {5,7,10,11},
  {8,9,10,11},
  {8,10,12,13},
  {9,11,14,15},
  {12,13,14,15}]

private def fourS : List (Finset (Fin 16)) := [
  {0,6,10,15},
  {0,6,11,13},
  {0,7,8,15},
  {0,7,9,13},
  {1,4,10,15},
  {1,4,11,13},
  {1,5,8,15},
  {1,5,9,13},
  {2,6,10,14},
  {2,6,11,12},
  {2,7,8,14},
  {2,7,9,12},
  {3,4,10,14},
  {3,4,11,12},
  {3,5,8,14},
  {3,5,9,12}]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem four_profile : Profile (layerGraph 4) 4 4 := by
  apply certified (cs := fourC) (ss := fourS)
  all_goals try unfold Covers
  all_goals decide +kernel

private def fiveC : List (Finset (Fin 20)) := [
  {0,1,2,3},
  {0,1,16,18},
  {0,2,4,5},
  {1,3,6,7},
  {2,3,17,19},
  {4,5,6,7},
  {4,6,8,9},
  {5,7,10,11},
  {8,9,10,11},
  {8,10,12,13},
  {9,11,14,15},
  {12,13,14,15},
  {12,14,16,17},
  {13,15,18,19},
  {16,17,18,19}]

private def fiveS : List (Finset (Fin 20)) := [
  {0,6,10,14,19},
  {0,6,10,15,17},
  {0,6,11,12,19},
  {0,6,11,13,17},
  {0,7,8,14,19},
  {0,7,8,15,17},
  {0,7,9,12,19},
  {0,7,9,13,17},
  {1,4,10,14,19},
  {1,4,10,15,17},
  {1,4,11,12,19},
  {1,4,11,13,17},
  {1,5,8,14,19},
  {1,5,8,15,17},
  {1,5,9,12,19},
  {1,5,9,13,17},
  {2,6,10,14,18},
  {2,6,10,15,16},
  {2,6,11,12,18},
  {2,6,11,13,16},
  {2,7,8,14,18},
  {2,7,8,15,16},
  {2,7,9,12,18},
  {2,7,9,13,16},
  {3,4,10,14,18},
  {3,4,10,15,16},
  {3,4,11,12,18},
  {3,4,11,13,16},
  {3,5,8,14,18},
  {3,5,8,15,16},
  {3,5,9,12,18},
  {3,5,9,13,16}]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem five_profile : Profile (layerGraph 5) 4 5 := by
  apply certified (cs := fiveC) (ss := fiveS)
  all_goals try unfold Covers
  all_goals decide +kernel

abbrev FiberVertex := Fin 16 ⊕ Fin 20
abbrev Vertex := Fin 9 × FiberVertex

private abbrev inner := layerGraph 4 ⊕g layerGraph 5
/-- The 324-vertex witness from the source, R[Q₄ ⊔ Q₅]. -/
def witness : SimpleGraph Vertex := lex rook inner

private instance : DecidableRel inner.Adj
  | .inl _, .inl _ => inferInstanceAs (Decidable ((layerGraph 4).Adj _ _))
  | .inr _, .inr _ => inferInstanceAs (Decidable ((layerGraph 5).Adj _ _))
  | .inl _, .inr _ | .inr _, .inl _ => isFalse (by simp)
instance : DecidableRel witness.Adj := inferInstanceAs (DecidableRel (lex rook inner).Adj)

private theorem profile : Profile witness 12 27 :=
  lex_profile rook_profile (sum_profile four_profile five_profile)

private theorem lex_connected [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    (common : ∀ x y, ∃ z, G.Adj x z ∧ G.Adj y z) : (lex G H).Connected := by
  constructor
  rintro ⟨x,u⟩ ⟨y,v⟩
  obtain ⟨z,hx,hy⟩ := common x y
  have a : (lex G H).Adj (x,u) (z,u) := Or.inl hx
  have b : (lex G H).Adj (z,u) (y,v) := Or.inl hy.symm
  exact a.reachable.trans b.reachable

/-- A third vertex distinguishes each ordered pair, both before and after complementation. -/
private def Separates (G : SimpleGraph V) := ∀ x y, x ≠ y →
  ∃ z, z ≠ x ∧ z ≠ y ∧ G.Adj x z ∧ ¬G.Adj y z

private lemma lex_separates (G : SimpleGraph V) (H : SimpleGraph W)
    (hg : Separates G) (hh : Separates H) : Separates (lex G H) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ hn
  by_cases e : a = b
  · subst b
    obtain ⟨w,hu,hv,ha,hb⟩ := hh u v (by grind)
    exact ⟨(a,w), by grind, by grind, Or.inr ⟨rfl,ha⟩, by simpa [lex] using hb⟩
  · obtain ⟨d,hd,he,ha,hb⟩ := hg a b e
    exact ⟨(d,u), by grind, by grind, Or.inl ha, by simp [lex,hb,Ne.symm he]⟩

private theorem irreducible {G : SimpleGraph V} (h : Separates G) :
    Function.Injective G.neighborSet ∧ Function.Injective Gᶜ.neighborSet := by
  constructor <;> intro x y he <;> by_contra hn <;> obtain ⟨z,_,hz,ha,hb⟩ := h x y hn
  · exact hb (show z ∈ G.neighborSet y from he ▸ ha)
  · have hy : z ∈ Gᶜ.neighborSet y := ⟨hz.symm,hb⟩
    have hx : z ∈ Gᶜ.neighborSet x := he.symm ▸ hy
    exact hx.2 ha

private def commonCount [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℕ :=
  (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card

private lemma common_invariant [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : G ≃g G) (x y : V) : commonCount G (e x) (e y) = commonCount G x y := by
  classical
  unfold commonCount
  have h : (univ.filter fun z => G.Adj (e x) z ∧ G.Adj (e y) z) =
      (univ.filter fun z => G.Adj x z ∧ G.Adj y z).image e := by
    ext z
    obtain ⟨w,rfl⟩ := e.surjective z
    simp [e.injective.eq_iff, e.map_rel_iff]
  rw [h, card_image_of_injective _ e.injective]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem regular : witness.IsRegularOfDegree 151 := by
  intro x
  rw [degree,neighborFinset_eq_filter]
  revert x
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem nontransitive : ¬ ∀ x y : Vertex, ∃ e : witness ≃g witness, e x = y := by
  let p : Vertex := (0,.inl 0)
  let q : Vertex := (0,.inr 0)
  let w : Vertex := (0,.inr 8)
  have hp : ∀ v, commonCount witness p v ≠ 145 := by decide +kernel
  have hq : commonCount witness q w = 145 := by decide +kernel
  intro ht
  obtain ⟨e,he⟩ := ht q p
  exact hp (e w) (he ▸ (common_invariant witness e q w).trans hq)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every maximal clique meets every maximal independent set, and all maximal
independent sets on each side have the displayed common size. Irreducibility
uses open neighborhoods, as in Definition 2.2 of the source. -/
theorem cis_counterexample :
    Fintype.card Vertex = 324 ∧ witness.IsRegularOfDegree 151 ∧
    witness.Connected ∧ witnessᶜ.Connected ∧
    Function.Injective witness.neighborSet ∧ Function.Injective witnessᶜ.neighborSet ∧
    (∀ s : Finset Vertex, Maximal witness.IsIndepSet (s : Set Vertex) → s.card = 27) ∧
    (∀ s : Finset Vertex, Maximal witnessᶜ.IsIndepSet (s : Set Vertex) → s.card = 12) ∧
    (∀ s t : Finset Vertex, Maximal witness.IsClique (s : Set Vertex) →
      Maximal witness.IsIndepSet (t : Set Vertex) → ∃ x, x ∈ s ∧ x ∈ t) ∧
    ¬ (∀ x y : Vertex, ∃ e : witness ≃g witness, e x = y) := by
  have sep := lex_separates rook inner (by unfold Separates; decide +kernel)
    (by unfold Separates; decide +kernel)
  obtain ⟨l,r⟩ := irreducible sep
  refine ⟨by decide,regular,lex_connected rook inner (by decide +kernel),?_,l,r,?_,?_,?_,
    nontransitive⟩
  · rw [witness,lex_compl]
    exact lex_connected _ _ (by decide +kernel)
  · intro s hs
    exact profile.stable s ((fixed_iff _ _).mpr ((isMaximalClique_compl s).mpr hs))
  · intro s hs
    exact profile.clique s ((fixed_iff _ _).mpr ((isMaximalIndepSet_compl s).mp hs))
  · intro s t hs ht
    exact profile.meet s t ((fixed_iff _ _).mpr hs)
      ((fixed_iff _ _).mpr ((isMaximalClique_compl t).mpr ht))

#print axioms cis_counterexample

end KiwiLean.Wave33_2
