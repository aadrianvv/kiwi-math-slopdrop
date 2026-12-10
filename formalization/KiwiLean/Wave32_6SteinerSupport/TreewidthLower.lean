import KiwiLean.Wave32_6SteinerSupport.Exact
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace KiwiLean.Wave32_6

open Finset

/-- Standard finite tree-decomposition data: bags cover vertices and graph
edges, and the index nodes carrying a vertex occupy a connected subtree. -/
structure TreeDecomp {V I : Type*} (G : SimpleGraph V) (T : SimpleGraph I) where
  tree : T.IsTree
  bag : I → Finset V
  covers : ∀ v, ∃ t, v ∈ bag t
  edge_bag : ∀ {u v}, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t
  support_connected : ∀ (v : V) (a b : {t : I // v ∈ bag t}),
    (T.induce {t | v ∈ bag t}).Reachable a b

variable {V I : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V} {T : SimpleGraph I}

theorem rtg_crosses_partition {α : Type*} {R : α → α → Prop}
    (used : α → Prop) {a b : α} (ha : used a) (hb : ¬used b)
    (h : Relation.ReflTransGen R a b) :
    ∃ x y, used x ∧ ¬used y ∧ R x y := by
  induction h with
  | refl => exact (hb ha).elim
  | @tail x y h e IH =>
    by_cases hx : used x
    · exact ⟨x,y,hx,hb,e⟩
    · exact IH hx

omit [DecidableEq V] [DecidableEq I] in
/-- If a vertex appears in bags on both sides of a single tree edge, it
appears in both endpoint bags. The proof uses just the running
intersection axiom and the fact that this is the unique crossing edge. -/
theorem TreeDecomp.in_adhesion_of_spans (D : TreeDecomp G T)
    (side : I → Prop) (a b : I)
    (hCut : ∀ {x y}, T.Adj x y → side x → ¬side y → x = a ∧ y = b)
    {v : V} {x y : I} (hx : v ∈ D.bag x) (hy : v ∈ D.bag y)
    (hs : side x) (ht : ¬side y) :
    v ∈ D.bag a ∧ v ∈ D.bag b := by
  have H := D.support_connected v ⟨x,hx⟩ ⟨y,hy⟩
  have H' := (SimpleGraph.reachable_iff_reflTransGen _ _).mp H
  obtain ⟨i,j,hi,hj,he⟩ := rtg_crosses_partition (fun s : {t // v ∈ D.bag t} => side s.val) hs ht H'
  obtain ⟨Ha,Hb⟩ := hCut (show T.Adj i.val j.val from he) hi hj
  exact ⟨Ha ▸ i.property,Hb ▸ j.property⟩

noncomputable def TreeDecomp.adhesion (D : TreeDecomp G T) (a b : I) : Finset V :=
  D.bag a ∩ D.bag b

def TreeDecomp.hasSide (D : TreeDecomp G T) (side : I → Prop) (v : V) : Prop :=
  ∃ x, v ∈ D.bag x ∧ side x

omit [DecidableEq I] in
theorem TreeDecomp.same_side_of_adj (D : TreeDecomp G T)
    (side : I → Prop) (a b : I)
    (hCut : ∀ {x y}, T.Adj x y → side x → ¬side y → x = a ∧ y = b)
    {u v : V} (hu : u ∉ D.adhesion a b) (hv : v ∉ D.adhesion a b)
    (he : G.Adj u v) : D.hasSide side u ↔ D.hasSide side v := by
  classical
  obtain ⟨z,huz,hvz⟩ := D.edge_bag he
  constructor
  · rintro ⟨x,hux,hs⟩
    by_cases hsz : side z
    · exact ⟨z,hvz,hsz⟩
    · obtain ⟨ha,hb⟩ := D.in_adhesion_of_spans side a b hCut hux huz hs hsz
      exact (hu (Finset.mem_inter.mpr ⟨ha,hb⟩)).elim
  · rintro ⟨x,hvx,hs⟩
    by_cases hsz : side z
    · exact ⟨z,huz,hsz⟩
    · obtain ⟨ha,hb⟩ := D.in_adhesion_of_spans side a b hCut hvx hvz hs hsz
      exact (hv (Finset.mem_inter.mpr ⟨ha,hb⟩)).elim

omit [DecidableEq I] in
theorem TreeDecomp.same_side_of_away (D : TreeDecomp G T)
    (side : I → Prop) (a b : I)
    (hCut : ∀ {x y}, T.Adj x y → side x → ¬side y → x = a ∧ y = b)
    {u v : V} (h : Away G (D.adhesion a b) u v) :
    D.hasSide side u ↔ D.hasSide side v := by
  induction h with
  | refl => exact Iff.rfl
  | tail h e hw IH => exact IH.trans (D.same_side_of_adj side a b hCut h.finish hw e)

open Finset
open scoped Sym2

variable {V I : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V} {T : SimpleGraph I}

def edgeSide (T : SimpleGraph I) (a b x : I) : Prop :=
  (T.deleteEdges {s(a,b)}).Reachable a x

omit [DecidableEq V] [DecidableEq I] in
theorem opposite_edge_side {a b : I} (ht : T.IsTree) (he : T.Adj a b) :
    ¬edgeSide T a b b := by
  exact (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic he)

omit [DecidableEq V] [DecidableEq I] in
theorem edge_cut_crossing {a b x y : I} (ht : T.IsTree) (he : T.Adj a b)
    (hxy : T.Adj x y) (hx : edgeSide T a b x) (hy : ¬edgeSide T a b y) :
    x = a ∧ y = b := by
  classical
  by_contra! h
  have hb : ¬edgeSide T a b b := opposite_edge_side ht he
  have heq : s(x,y) ≠ s(a,b) := by
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h rfl rfl
    · exact hb hx
  have hd : (T.deleteEdges {s(a,b)}).Adj x y := by
    exact ⟨hxy, by simp [heq]⟩
  exact hy (hx.trans hd.reachable)

omit [DecidableEq V] [DecidableEq I] in
theorem edge_sides_cover {a b : I} (ht : T.Connected) {x : I} :
    edgeSide T a b x ∨ edgeSide T b a x := by
  classical
  have H := (SimpleGraph.reachable_iff_reflTransGen a x).mp (ht a x)
  induction H with
  | refl => exact Or.inl SimpleGraph.Reachable.rfl
  | @tail u v _ he IH =>
    by_cases h : s(u,v) = s(a,b)
    · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr SimpleGraph.Reachable.rfl
      · exact Or.inl SimpleGraph.Reachable.rfl
    · have h1 : (T.deleteEdges {s(a,b)}).Adj u v := ⟨he,by simp [h]⟩
      have h2 : (T.deleteEdges {s(b,a)}).Adj u v := by rw [show s(b,a) = s(a,b) from Sym2.eq_swap]; exact h1
      exact IH.imp (fun ha => ha.trans h1.reachable) (fun hb => hb.trans h2.reachable)

omit [DecidableEq V] [DecidableEq I] in
theorem edge_sides_disjoint {a b x : I} (ht : T.IsTree) (he : T.Adj a b)
    (h1 : edgeSide T a b x) (h2 : edgeSide T b a x) : False := by
  have h2' : (T.deleteEdges {s(a,b)}).Reachable b x := by simpa [edgeSide, Sym2.eq_swap] using h2
  exact opposite_edge_side ht he (h1.trans h2'.symm)

omit [DecidableEq I] in
theorem TreeDecomp.vertex_side_complement (D : TreeDecomp G T) {a b : I} (he : T.Adj a b)
    {v : V} (hv : v ∉ D.adhesion a b) :
    D.hasSide (edgeSide T a b) v ↔ ¬D.hasSide (edgeSide T b a) v := by
  constructor
  · intro h1 h2
    obtain ⟨x,hx,hs⟩ := h1
    obtain ⟨y,hy,ht⟩ := h2
    have H := D.in_adhesion_of_spans _ a b (edge_cut_crossing D.tree he) hx hy hs
      (fun hh => edge_sides_disjoint D.tree he hh ht)
    exact hv (Finset.mem_inter.mpr H)
  · intro h
    obtain ⟨x,hx⟩ := D.covers v
    rcases edge_sides_cover (a := a) (b := b) D.tree.connected (x := x) with hs | hs
    · exact ⟨x,hx,hs⟩
    · exact (h ⟨x,hx,hs⟩).elim

open Finset
open scoped Sym2

variable {V I : Type*} [DecidableEq V] [DecidableEq I] [Fintype I] {G : SimpleGraph V} {T : SimpleGraph I}

omit [DecidableEq V] [DecidableEq I] [Fintype I] in
theorem tree_edge_towards (ht : T.IsTree) {a z : I} (hne : a ≠ z) :
    ∃ b, T.Adj a b ∧ edgeSide T b a z := by
  classical
  obtain ⟨w⟩ := ht.connected a z
  have hp := w.toPath.property
  generalize hw : w.toPath.val = p at hp
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ b _ he t =>
    refine ⟨b,he,?_⟩
    apply (SimpleGraph.reachable_deleteEdges_iff_exists_walk (G := T)).mpr
    refine ⟨t,?_⟩
    intro ht'
    have hm := t.snd_mem_support_of_mem_edges ht'
    have H := hp.support_nodup
    simp at H
    exact H.1 hm

omit [DecidableEq V] [DecidableEq I] in
/-- An orientation of the edges of a finite tree with no antiparallel
arrows has a sink, by counting edges. -/
theorem finite_tree_sink (ht : T.IsTree) (O : I → I → Prop)
    (hO : ∀ a b, O a b → T.Adj a b)
    (hanti : ∀ a b, O a b → ¬O b a) :
    ∃ a : I, ∀ b, ¬O a b := by
  classical
  by_contra! h
  let next (a : I) := Classical.choose (h a)
  have hn (a : I) : O a (next a) := Classical.choose_spec (h a)
  let f (a : I) : T.edgeSet := ⟨s(a,next a),T.mem_edgeSet.mpr (hO a _ (hn a))⟩
  have inj : Function.Injective f := by
    intro a b he
    have H : s(a,next a) = s(b,next b) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp H with H | ⟨h1,h2⟩
    · exact H.1
    · have Ho := hn b
      rw [← h1,← h2] at Ho
      exact (hanti a (next a) (hn a) Ho).elim
  have hcard := Nat.card_le_card_of_injective f inj
  have ht' := SimpleGraph.isTree_iff_connected_and_card.mp ht
  omega

omit [DecidableEq I] in
/-- A haven of order r+1 forces some bag to have at least r+1 vertices. -/
theorem TreeDecomp.haven_bag_lower (D : TreeDecomp G T)
    {r : ℕ} (H : Haven G r) : ∃ t, r < (D.bag t).card := by
  classical
  by_contra! hbag
  have hA (a b : I) : (D.adhesion a b).card ≤ r :=
    (Finset.card_le_card Finset.inter_subset_left).trans (hbag a)
  let O (a b : I) : Prop := T.Adj a b ∧ ∃ x ∈ H.region (D.adhesion a b),
    D.hasSide (edgeSide T b a) x
  have hanti (a b : I) (hab : O a b) : ¬O b a := by
    intro hba
    obtain ⟨ha,x,hx,hxs⟩ := hab
    obtain ⟨hb,y,hy,hys⟩ := hba
    have he : D.adhesion b a = D.adhesion a b := by simp [TreeDecomp.adhesion,Finset.inter_comm]
    rw [he] at hy
    have Hpath := H.reachable (hA a b) hx hy
    have Hside := D.same_side_of_away (edgeSide T a b) a b (edge_cut_crossing D.tree ha) Hpath
    exact ((D.vertex_side_complement ha (H.avoids (hA a b) hx)).mp (Hside.mpr hys)) hxs
  obtain ⟨t,ht⟩ := finite_tree_sink D.tree O (fun _ _ h => h.1) hanti
  obtain ⟨x,hx⟩ := H.nonempty (hbag t)
  obtain ⟨z,hz⟩ := D.covers x
  have hne : t ≠ z := fun he => H.avoids (hbag t) hx (he.symm ▸ hz)
  obtain ⟨b,hb,hside⟩ := tree_edge_towards D.tree hne
  have Hsub : D.adhesion t b ⊆ D.bag t := Finset.inter_subset_left
  exact ht b ⟨hb,x,H.mono_component Hsub (hbag t) hx,⟨z,hz,hside⟩⟩

end KiwiLean.Wave32_6
