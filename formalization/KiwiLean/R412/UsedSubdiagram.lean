
import KiwiLean.R412.UsedRoute

/-! The exact incidence subdiagram supported by the union of the
chosen unit routes. It is connected, keeps the mapped source vertices
and can be equipped with its own intrinsic interval metric. -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

namespace Diagram

structure IncidenceEmbedding {V E V' E' : Type*} (H : Diagram V E) (K : Diagram V' E') where
  vertex : V ↪ V'
  edge : E ↪ E'
  src : ∀ e, vertex (H.src e) = K.src (edge e)
  dst : ∀ e, vertex (H.dst e) = K.dst (edge e)

namespace IncidenceEmbedding

variable {V E U F W L : Type*} {H : Diagram V E} {K : Diagram U F} {J : Diagram W L}

def comp (a : H.IncidenceEmbedding K) (b : K.IncidenceEmbedding J) :
    H.IncidenceEmbedding J where
  vertex := ⟨fun x => b.vertex (a.vertex x),b.vertex.injective.comp a.vertex.injective⟩
  edge := ⟨fun e => b.edge (a.edge e),b.edge.injective.comp a.edge.injective⟩
  src e := by change b.vertex (a.vertex (H.src e)) = J.src (b.edge (a.edge e)); rw [a.src,b.src]
  dst e := by change b.vertex (a.vertex (H.dst e)) = J.dst (b.edge (a.edge e)); rw [a.dst,b.dst]

def turned (a : H.IncidenceEmbedding K) (b : F → Bool) :
    (H.turn (fun e => b (a.edge e))).IncidenceEmbedding (K.turn b) where
  vertex := a.vertex
  edge := a.edge
  src e := by cases h : b (a.edge e) <;> simp [Diagram.turn,h,a.src,a.dst]
  dst e := by cases h : b (a.edge e) <;> simp [Diagram.turn,h,a.src,a.dst]

end IncidenceEmbedding

variable {V E X : Type*} {G : SimpleGraph X} (H : Diagram V E)

structure SourceRoutes (w : E → ℝ) (send : X → V) where
  support : X → X → Finset E
  route : ∀ x y, G.Adj x y → H.Visits (support x y) (send x) (send y)
  budget : ∀ x y, (∑ e∈support x y,w e)≤1
  quiet : ∀ x y, ¬G.Adj x y → support x y=∅

namespace SourceRoutes

variable {H} {w : E → ℝ} {send : X → V} (R : H.SourceRoutes (G:=G) w send)

def of_intrinsic {Y : Type*} [MetricSpace Y] [Fintype E] [Nonempty E]
    {O : Host Y E} {p : V → Y} (A : H.Intrinsic O p) (hH : H.Whole)
    (send : X → V) (jump : ∀ x y, G.Adj x y → dist (p (send x)) (p (send y))≤1) :
    H.SourceRoutes (G:=G) O.length send := by
  choose S hS hcost using fun x y => A.vertex_visits hH (send x) (send y)
  refine ⟨fun x y => if G.Adj x y then S x y else ∅,?_,?_,?_⟩
  · intro x y he
    simpa only [ite_eq_left he] using hS x y
  · intro x y
    by_cases h : G.Adj x y
    · rw [ite_eq_left h,hcost]
      exact jump x y h
    · simp [h]
  · intro x y nh
    exact ite_eq_right nh

variable [Fintype X]

def edges (R : H.SourceRoutes (G:=G) w send) : Finset E :=
  (univ : Finset (X×X)).biUnion fun i => R.support i.1 i.2

theorem support_edges (x y : X) : R.support x y ⊆ R.edges :=
  fun _ h => mem_biUnion.mpr ⟨(x,y),mem_univ _,h⟩

theorem source_linked (hG : G.Connected) (x y : X) :
    H.Linked R.edges (send x) (send y) := by
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist x y
  clear hp
  induction p with
  | nil => exact Linked.refl _
  | @cons a b c h _ ih =>
    exact (((R.route a b h).linked).mono (R.support_edges a b)).trans ih

def Carrier (R : H.SourceRoutes (G:=G) w send) (base : X) :=
  {v : V // H.Linked R.edges (send base) v}

def useSend (hG : G.Connected) (base x : X) : R.Carrier base :=
  ⟨send x,R.source_linked hG base x⟩

theorem edge_sources (hG : G.Connected) (base : X) {e : E} (he : e∈R.edges) :
    H.Linked R.edges (send base) (H.src e) := by
  obtain ⟨⟨x,y⟩,_,h⟩ := mem_biUnion.mp he
  have adj : G.Adj x y := by
    by_contra n
    rw [R.quiet _ _ n] at h
    exact notMem_empty _ h
  exact (R.source_linked hG base x).trans
    (((R.route _ _ adj).reaches e h).mono (R.support_edges x y))

def usedDiagram (hG : G.Connected) (base : X) : Diagram (R.Carrier base) R.edges where
  src e := ⟨e.val |> H.src,R.edge_sources hG base e.property⟩
  dst e := ⟨e.val |> H.dst,(R.edge_sources hG base e.property).trans (Linked.edge e.property)⟩

def inclusion (hG : G.Connected) (base : X) : (R.usedDiagram hG base).IncidenceEmbedding H where
  vertex := Function.Embedding.subtype _
  edge := Function.Embedding.subtype _
  src _ := rfl
  dst _ := rfl

theorem edges_nonempty [Nontrivial X] (hG : G.Connected) (hinj : Function.Injective send) :
    Nonempty R.edges := by
  obtain ⟨x,y,hne⟩ := exists_pair_ne X
  have nc : R.edges≠∅ := by
    intro he
    apply hne
    exact hinj (Linked.empty (he ▸ R.source_linked hG x y))
  obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr nc
  exact ⟨⟨e,he⟩⟩

theorem whole (hG : G.Connected) (base : X) : (R.usedDiagram hG base).Whole := by
  intro u v P stable
  let Q : V → Prop := fun x => ∃ h : H.Linked R.edges (send base) x, P ⟨x,h⟩
  have view (x : R.Carrier base) : Q x.val ↔ P x := by
    constructor
    · rintro ⟨h,hP⟩
      exact hP
    · intro h
      exact ⟨x.property,h⟩
  have fixed : H.Stable R.edges Q := by
    intro e he
    let j : R.edges := ⟨e,he⟩
    exact (view ((R.usedDiagram hG base).src j)).trans
      ((stable j (mem_univ j)).trans (view ((R.usedDiagram hG base).dst j)).symm)
  exact (view u).symm.trans
    (((u.property.symm.trans v.property) Q fixed).trans (view v))

def subSupport (A : Finset E) : Finset R.edges :=
  univ.filter fun e => e.val∈A

@[simp] theorem mem_subSupport {A : Finset E} {e : R.edges} :
    e∈R.subSupport A ↔ e.val∈A := by simp [subSupport]

theorem subSupport_union (A B : Finset E) :
    R.subSupport (A∪B)=R.subSupport A∪R.subSupport B := by ext e; simp

theorem subSupport_disjoint {A B : Finset E} (h : Disjoint A B) :
    Disjoint (R.subSupport A) (R.subSupport B) :=
  Finset.disjoint_left.mpr fun _ hA hB => Finset.disjoint_left.mp h (R.mem_subSupport.mp hA) (R.mem_subSupport.mp hB)

theorem subSupport_sum {S : Finset E} (hS : S⊆R.edges) :
    (∑ e∈R.subSupport S,w e.val)=∑ e∈S,w e := by
  let incl : R.edges ↪ E := Function.Embedding.subtype _
  have hEq : (R.subSupport S).map incl=S := by
    ext x
    constructor
    · rintro h
      obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      exact R.mem_subSupport.mp hj
    · intro h
      exact mem_map.mpr ⟨⟨x,hS h⟩,R.mem_subSupport.mpr h,rfl⟩
  calc
    _ = ∑ e∈(R.subSupport S).map incl,w e := (sum_map ..).symm
    _ = _ := congrArg (fun A : Finset E => ∑ e∈A,w e) hEq

theorem visits_restrict (hG : G.Connected) (base : X) {A : Finset E} {u v : V}
    (P : H.Visits A u v) (hu : H.Linked R.edges (send base) u)
    (hv : H.Linked R.edges (send base) v) (hA : A⊆R.edges) :
    (R.usedDiagram hG base).Visits (R.subSupport A) ⟨u,hu⟩ ⟨v,hv⟩ := by
  induction P with
  | stay x =>
    have E : R.subSupport ∅=∅ := by ext e; simp
    rw [E]
    exact .stay _
  | forward e =>
    let j : R.edges := ⟨e,hA (mem_singleton_self e)⟩
    have E : R.subSupport {e}={j} := by
      ext k
      simp only [mem_subSupport,mem_singleton,Subtype.ext_iff]
      rfl
    rw [E]
    exact .forward j
  | backward e =>
    let j : R.edges := ⟨e,hA (mem_singleton_self e)⟩
    have E : R.subSupport {e}={j} := by
      ext k
      simp only [mem_subSupport,mem_singleton,Subtype.ext_iff]
      rfl
    rw [E]
    exact .backward j
  | @join A B x y z P Q hd ih ih' =>
    have hA' : A⊆R.edges := subset_union_left.trans hA
    have hB' : B⊆R.edges := subset_union_right.trans hA
    have hy := hu.trans (P.linked.mono hA')
    have hEq : R.subSupport (A∪B)=
        @Union.union (Finset R.edges) (@Finset.instUnion R.edges (Classical.decEq _))
          (R.subSupport A) (R.subSupport B) := by
      ext e
      simp only [mem_subSupport,mem_union]
    rw [hEq]
    exact Visits.join (ih hu hy hA') (ih' hy hv hB') (R.subSupport_disjoint hd)

end SourceRoutes

#print axioms SourceRoutes.of_intrinsic
#print axioms SourceRoutes.whole
#print axioms SourceRoutes.visits_restrict

end Diagram
end KiwiLean.R412.Routing

