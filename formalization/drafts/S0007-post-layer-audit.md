cat: /tmp/kiwi-lean-dec22/formalization/S0007-POST-LAYER-AUDIT.md: No such file or directory

## Uncompiled source: CorridorSeal.lean

````lean
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-! From a short-edge forcing rule to canonical maximal endpoint cliques.
This purely finite statement does not postulate anything about outsiders.
The forcing rule itself is the locally quantitative electrical conclusion;
it must be independently instantiated for a Kemeny maximizer. -/
namespace KiwiLean.S0007
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The common *closed* neighborhood of a clique seed, including the seed. -/
noncomputable def corridorSeal (G : SimpleGraph V) (P : Finset V) : Finset V := by
  classical
  exact univ.filter (fun x ↦ ∀ p∈P, x=p ∨ G.Adj x p)

@[simp] lemma mem_corridorSeal {G : SimpleGraph V} {P : Finset V} {x : V} :
    x∈corridorSeal G P ↔ ∀ p∈P, x=p ∨ G.Adj x p := by
  classical simp [corridorSeal]

/-- If all pairs within two steps of C with k common neighbors are edges,
then the seal of any clique seed P ⊆ C of size at least k+2 is a clique.
Every outsider has strictly fewer than k neighbors in the *whole seal*,
not just the seed. Thus the bound survives arbitrarily small exceptions. -/
theorem corridorSeal_clique_and_cap (G : SimpleGraph V) [DecidableRel G.Adj]
    (C P : Finset V) (k : ℕ) (hk : 0<k) (hlarge : k+2≤P.card)
    (hPC : P⊆C) (hP : G.IsClique (P : Set V))
    (force : ∀ x y : V, (∃ a∈C, G.dist a x≤2) → (∃ b∈C, G.dist b y≤2) → x≠y →
      ∀ D : Finset V, k≤D.card → (∀ w∈D, G.Adj x w ∧ G.Adj y w) → G.Adj x y) :
    let A := corridorSeal G P
    P⊆A ∧ G.IsClique (A : Set V) ∧
      (∀ a∈P, ∀ x∈A, G.dist a x≤1) ∧
      (∀ z∉A, (A.filter (G.Adj z)).card<k) := by
  classical
  let A := corridorSeal G P
  change P⊆A ∧ G.IsClique (A : Set V) ∧ _ ∧ _
  have sub : P⊆A := by
    intro x hx
    apply mem_corridorSeal.mpr
    intro p hp
    by_cases h : x=p
    · exact Or.inl h
    · exact Or.inr (hP hx hp h)
  have near (p : V) (hp : p∈P) (x : V) (hx : x∈A) : G.dist p x≤1 := by
    rcases mem_corridorSeal.mp hx p hp with h|h
    · subst x; simp
    · exact (SimpleGraph.dist_eq_one_iff_adj.mpr h.symm).le
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0<P.card)
  have near₂ (x : V) (hx : x∈A) : ∃ a∈C,G.dist a x≤2 :=
    ⟨p,hPC hp,(near p hp x hx).trans (by decide)⟩
  have clique : G.IsClique (A : Set V) := by
    intro x hx y hy hxy
    let D := (P.erase x).erase y
    have big : k≤D.card := by
      have h₁ := Finset.pred_card_le_card_erase (s:=P) (a:=x)
      have h₂ := Finset.pred_card_le_card_erase (s:=P.erase x) (a:=y)
      dsimp only [D]; omega
    apply force x y (near₂ x hx) (near₂ y hy) hxy D big
    intro w hw
    obtain ⟨hwy,hw'⟩ := mem_erase.mp hw
    obtain ⟨hwx,hwP⟩ := mem_erase.mp hw'
    exact ⟨(mem_corridorSeal.mp hx w hwP).resolve_left hwx.symm,
      (mem_corridorSeal.mp hy w hwP).resolve_left hwy.symm⟩
  refine ⟨sub,clique,near,?_⟩
  intro z hz
  let D := A.filter (G.Adj z)
  change D.card<k
  by_contra! hbig
  have hy : ¬ ∀ y∈P,z=y ∨ G.Adj z y := fun h ↦ hz (mem_corridorSeal.mpr h)
  push_neg at hy
  obtain ⟨y,hy,hzy,hnot⟩ := hy
  obtain ⟨w,hw⟩ := card_pos.mp (hk.trans_le hbig)
  obtain ⟨hwA,hzw⟩ := mem_filter.mp hw
  have nearz : G.dist y z≤2 := by
    have h₁ := near y hy w hwA
    have h₂ := hzw.symm.reachable.dist_triangle_right y
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hzw.symm] at h₂
    omega
  apply hnot
  apply force z y ⟨y,hPC hy,nearz⟩ (near₂ y (sub hy)) hzy D hbig
  intro u hu
  obtain ⟨huA,hzu⟩ := mem_filter.mp hu
  have hyu : y≠u := by
    rintro rfl
    exact hnot hzu
  exact ⟨hzu,clique (sub hy) huA hyu⟩

#print axioms corridorSeal_clique_and_cap
end KiwiLean.S0007

````

## Uncompiled source: CorridorDegreeBudget.lean

````lean
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

/-! Count residual *directed* incidences. This avoids any dependence on
unordered-edge multiplicities when transporting the true degree volumes.
The inputs count neighbors into the actual support and classify the contacts
at the two corridor tips; neither probability nor asymptotic arithmetic is
an assumption of the combinatorial lemma. -/
namespace KiwiLean.S0007
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The extra edges, on the full vertex type including omitted vertices. -/
def corridorResidual (G H : SimpleGraph V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ ¬H.Adj i j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,fun h' ↦ h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

instance corridorResidualDec (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (corridorResidual G H).Adj := fun i j ↦
  inferInstanceAs (Decidable (G.Adj i j ∧ ¬H.Adj i j))

private def orderedInc (R : SimpleGraph V) [DecidableRel R.Adj] (S T : Finset V) : ℕ :=
  ∑ x∈S,∑ y∈T,if R.Adj x y then 1 else 0

private lemma degree_indicator (R : SimpleGraph V) [DecidableRel R.Adj] (x : V) :
    R.degree x=∑ y,if R.Adj x y then 1 else 0 := by
  rw [←R.card_neighborFinset_eq_degree,R.neighborFinset_eq_filter,Finset.card_filter]

/-- The change of total degree is the *full* directed residual degree sum. -/
theorem corridorResidual_degree (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hle : H≤G) : (∑ x,G.degree x)=(∑ x,H.degree x)+∑ x,(corridorResidual G H).degree x := by
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [degree_indicator,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  change (if G.Adj x y then 1 else 0) =
    (if H.Adj x y then 1 else 0)+(if G.Adj x y ∧ ¬H.Adj x y then 1 else 0)
  by_cases hh : H.Adj x y
  · simp [hh,hle hh]
  · simp [hh]

private lemma orderedInc_symm (R : SimpleGraph V) [DecidableRel R.Adj] (S T : Finset V) :
    orderedInc R S T=orderedInc R T S := by
  unfold orderedInc
  rw [Finset.sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by rw [R.adj_comm x y]

private lemma orderedInc_union (R : SimpleGraph V) [DecidableRel R.Adj] {S T : Finset V}
    (h : Disjoint S T) (U : Finset V) : orderedInc R (S∪T) U=orderedInc R S U+orderedInc R T U :=
  Finset.sum_union h

private lemma orderedInc_bound (R : SimpleGraph V) [DecidableRel R.Adj] (S T : Finset V)
    {b : ℕ} (h : ∀ x∈S,(T.filter (R.Adj x)).card≤b) : orderedInc R S T≤S.card*b := by
  calc
    _ ≤ ∑ _x∈S,b := Finset.sum_le_sum (fun x hx ↦ by simpa only [Finset.card_filter] using h x hx)
    _ = _ := by simp

/-- Old-old extra edges are covered by the terminal path vertices; this
bounds both orientations, including when both endpoints are terminals. -/
private lemma orderedInc_old (R : SimpleGraph V) [DecidableRel R.Adj] (U T : Finset V)
    (htu : T⊆U) (hcover : ∀ x∈U,∀ y∈U,R.Adj x y → x∈T ∨ y∈T) :
    orderedInc R U U≤2*orderedInc R T U := by
  let W := U \ T
  have hw : W∪T=U := Finset.sdiff_union_of_subset htu
  have hd : Disjoint W T := Finset.sdiff_disjoint
  have row (S) : orderedInc R U S=orderedInc R W S+orderedInc R T S := by
    calc
      _ = orderedInc R (W∪T) S := by rw [hw]
      _ = _ := orderedInc_union R hd S
  have col (S) : orderedInc R S U=orderedInc R S W+orderedInc R S T :=
    (orderedInc_symm R S U).trans ((row S).trans
      (congrArg₂ Nat.add (orderedInc_symm R W S) (orderedInc_symm R T S)))
  have empty : orderedInc R W W=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    obtain ⟨hxU,hxN⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyU,hyN⟩ := Finset.mem_sdiff.mp hy
    exact ite_eq_right (fun h ↦ (hcover x hxU y hyU h).elim hxN hyN)
  have h₁ := row U
  have h₂ := col W
  have h₃ := col T
  have h₄ := orderedInc_symm R W T
  omega

/-- Degree-budget interface for the actual omitted-vertex set O, its
complement U, and a terminal cover T of the old-old residual edges.
No division by |O|: this remains informative at |O|=0 and |O|=1. -/
theorem corridor_residual_degree_budget (R : SimpleGraph V) [DecidableRel R.Adj]
    (O U T : Finset V) (hpart : O∪U=univ) (hdis : Disjoint O U) (htu : T⊆U)
    (hcover : ∀ x∈U,∀ y∈U,R.Adj x y → x∈T ∨ y∈T)
    (b c : ℕ) (hO : ∀ z∈O,(U.filter (R.Adj z)).card≤b)
    (hT : ∀ z∈T,(U.filter (R.Adj z)).card≤c) :
    (∑ x,R.degree x)≤O.card*(O.card-1)+2*(O.card*b)+2*(T.card*c) := by
  have row (S) : orderedInc R univ S=orderedInc R O S+orderedInc R U S := by
    calc
      _ = orderedInc R (O∪U) S := by rw [hpart]
      _ = _ := orderedInc_union R hdis S
  have col (S) : orderedInc R S univ=orderedInc R S O+orderedInc R S U :=
    (orderedInc_symm R S univ).trans ((row S).trans
      (congrArg₂ Nat.add (orderedInc_symm R O S) (orderedInc_symm R U S)))
  have self : orderedInc R O O≤O.card*(O.card-1) := by
    apply orderedInc_bound
    intro z hz
    rw [← Finset.card_erase_of_mem hz]
    apply card_le_card
    intro w hw
    obtain ⟨hw,hzw⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_erase.mpr ⟨hzw.ne.symm,hw⟩
  have deg : (∑x,R.degree x)=orderedInc R univ univ := by simp only [orderedInc,degree_indicator]
  have a₁ := row univ
  have a₂ := col O
  have a₃ := col U
  have a₄ := orderedInc_symm R O U
  have co := orderedInc_bound R O U hO
  have ct := orderedInc_bound R T U hT
  have oo := orderedInc_old R U T htu hcover
  omega

#print axioms corridorResidual_degree
#print axioms corridor_residual_degree_budget
end KiwiLean.S0007

````

## Uncompiled source: CorridorRelabel.lean

````lean
import KiwiLean.S0007.NetworkBounds

/-! True same-order comparisons: network equivalences, not bare card
identities, preserve the actual simple-random-walk random-target value. -/
namespace KiwiLean.S0007.Electrical
open Finset
variable {V W : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  [Fintype W] [DecidableEq W] [Nontrivial W]

/-- Isometric conductance data give the same Kemeny value at arbitrary
starting vertices. No additional uniqueness result for Poisson solutions
is needed: two embedded Rayleigh comparisons transport every resistance. -/
theorem randomTarget_equiv_conductance (A : Network V) (B : Network W) (e : V ≃ W)
    (hc : ∀ i j,A.c i j=B.c (e i) (e j)) (x : V) (y : W) :
    randomTarget A x=randomTarget B y := by
  have hd (i : V) : degreeMass A i=degreeMass B (e i) := by
    change (∑j,A.c i j)=∑j,B.c (e i) j
    simp_rw [hc]
    exact e.sum_comp (B.c (e i))
  have hback (i j : W) : B.c i j≤A.c (e.symm i) (e.symm j) := by rw [hc]; simp
  have hr (i j : V) : resistance A i j=resistance B (e i) (e j) := by
    apply le_antisymm
    · simpa only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using
        rayleigh_embedded B A e.symm.toEmbedding hback (e i) (e j)
    · exact rayleigh_embedded A B e.toEmbedding (fun i j ↦ (hc i j).le) i j
  have hm : weightMass (degreeMass A)=weightMass (degreeMass B) := by
    unfold weightMass
    simp_rw [hd]
    exact e.sum_comp (degreeMass B)
  let w := fun i j : W ↦ degreeMass B i*degreeMass B j*resistance B i j
  have hs : weightSum (degreeMass A) (degreeMass A) (resistance A) =
      weightSum (degreeMass B) (degreeMass B) (resistance B) := by
    unfold weightSum
    simp_rw [hd,hr]
    change (∑i,∑j,w (e i) (e j))=∑i,∑j,w i j
    calc
      _ = ∑i,∑j,w (e i) j := Finset.sum_congr rfl fun i _ ↦ e.sum_comp (w (e i))
      _ = _ := e.sum_comp (fun i ↦ ∑j,w i j)
  rw [kemeny_eq_weighted_resistance,kemeny_eq_weighted_resistance]
  simp only [weightedK,weightedNumerator,hs,hm]

/-- In particular, a graph competitor may be pulled back along any
vertex bijection, exactly matching a fixed-vertex global maximum. -/
theorem randomTarget_graphIso (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hG : G.Connected) (hH : H.Connected)
    (e : G ≃g H) (x : V) (y : W) :
    randomTarget (ofGraph G hG) x=randomTarget (ofGraph H hH) y := by
  refine randomTarget_equiv_conductance _ _ e.toEquiv ?_ x y
  intro i j
  change (if G.Adj i j then (1:ℝ) else 0)=(if H.Adj (e i) (e j) then 1 else 0)
  rw [e.map_adj_iff]

#print axioms randomTarget_equiv_conductance
#print axioms randomTarget_graphIso
end KiwiLean.S0007.Electrical

````

## Uncompiled source: CorridorActualPartition.lean

````lean
import KiwiLean.S0007.CorridorGeometry
import KiwiLean.S0007.CorridorDegreeBudget

/-! Partition and degree estimate on the actual maximizing-graph vertex
type. The support graph deliberately retains the specified terminal
attachments only: it is not the graph induced by the old vertices. -/
namespace KiwiLean.S0007
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : V}

noncomputable def corridorInterior (p : G.Walk s t) : Finset V :=
  (range (p.length-1)).image (fun i ↦ p.getVert (i+1))

@[simp] lemma mem_corridorInterior (p : G.Walk s t) (x : V) :
    x∈corridorInterior p ↔ ∃ i : ℕ, 0<i ∧ i<p.length ∧ x=p.getVert i := by
  simp only [corridorInterior,mem_image,mem_range]
  constructor
  · rintro ⟨i,h,he⟩
    exact ⟨i+1,by omega,by omega,he.symm⟩
  · rintro ⟨i,hi,hi',he⟩
    refine ⟨i-1,by omega,?_⟩
    rw [show i-1+1=i by omega]; exact he.symm

private def walkLink (p : G.Walk s t) (x y : V) : Prop :=
  ∃ i<p.length, (x=p.getVert i ∧ y=p.getVert (i+1)) ∨ (y=p.getVert i ∧ x=p.getVert (i+1))

/-- The selected clique edges and the actual consecutive edges of p; all
other vertices are isolated. When A,B are cliques, this is the bare core. -/
def corridorSupportGraph (A B : Finset V) (p : G.Walk s t) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((x∈A ∧ y∈A) ∨ (x∈B ∧ y∈B) ∨ walkLink p x y)
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm,?_⟩
    rcases h.2 with h|h|⟨i,hi,h⟩
    · exact Or.inl ⟨h.2,h.1⟩
    · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
    · exact Or.inr (Or.inr ⟨i,hi,h.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

noncomputable instance corridorSupportDec (A B : Finset V) (p : G.Walk s t) :
    DecidableRel (corridorSupportGraph A B p).Adj := fun _ _ ↦ Classical.propDecidable _

lemma corridorSupportGraph_le (A B : Finset V) (p : G.Walk s t) :
    corridorSupportGraph A B p≤G := fun _ _ h ↦ h.1

/-- Every old-old extra edge really is an attachment at the first or the
last internal path vertex. Geodesicity alone rules out all other cases. -/
theorem actual_extra_contacts (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (hD : 3≤p.length)
    {x y : V} (hx : x∈(A∪B)∪corridorInterior p) (hy : y∈(A∪B)∪corridorInterior p)
    (he : (corridorResidual G (corridorSupportGraph A B p)).Adj x y) :
    (x∈A ∧ y=p.getVert 1) ∨ (x∈B ∧ y=p.getVert (p.length-1)) ∨
    (y∈A ∧ x=p.getVert 1) ∨ (y∈B ∧ x=p.getVert (p.length-1)) := by
  have hp : p.length=G.dist s t := le_antisymm (hmin s hs t ht) (G.dist_le p)
  have hs' (a) (ha : a∈A) (b) (hb : b∈B) (v : G.Walk a b) : p.length≤v.length :=
    (hmin a ha b hb).trans (G.dist_le v)
  let U := (A∪B)∪corridorInterior p
  let R := corridorResidual G (corridorSupportGraph A B p)
  have left {i j : V} (hia : i∈A) (hju : j∈U) (e : R.Adj i j) : j=p.getVert 1 := by
    change G.Adj i j ∧ ¬(corridorSupportGraph A B p).Adj i j at e
    rcases mem_union.mp hju with h|h
    · rcases mem_union.mp h with h|h
      · exact False.elim (e.2 ⟨e.1,Or.inl ⟨hia,h⟩⟩)
      · have d := hmin i hia j h
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr e.1] at d
        omega
    · obtain ⟨v,hv,hv',rfl⟩ := (mem_corridorInterior p j).mp h
      have d := (cluster_corridor_attachments A B p hs ht hs' v hv'.le).1 i hia e.1
      rw [show v=1 by omega]
  have right {i j : V} (hib : i∈B) (hju : j∈U) (e : R.Adj i j) : j=p.getVert (p.length-1) := by
    change G.Adj i j ∧ ¬(corridorSupportGraph A B p).Adj i j at e
    rcases mem_union.mp hju with h|h
    · rcases mem_union.mp h with h|h
      · have d := hmin j h i hib
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr e.1.symm] at d
        omega
      · exact False.elim (e.2 ⟨e.1,Or.inr (Or.inl ⟨hib,h⟩)⟩)
    · obtain ⟨v,hv,hv',rfl⟩ := (mem_corridorInterior p j).mp h
      have d := (cluster_corridor_attachments A B p hs ht hs' v hv'.le).2 i hib e.1
      rw [show v=p.length-1 by omega]
  have interior {i j : ℕ} (hi : i<p.length) (hj : j<p.length)
      (e : G.Adj (p.getVert i) (p.getVert j)) : walkLink p (p.getVert i) (p.getVert j) := by
    have ji := shortest_no_chord p hp i j hj.le e
    have ij := shortest_no_chord p hp j i hi.le e.symm
    have ne : i≠j := by rintro rfl; exact e.ne rfl
    rcases (show j=i+1 ∨ i=j+1 by omega) with h|h
    · exact ⟨i,hi,Or.inl ⟨rfl,congrArg p.getVert h⟩⟩
    · exact ⟨j,hj,Or.inr ⟨rfl,congrArg p.getVert h⟩⟩
  rcases mem_union.mp hx with hx'|hx'
  · rcases mem_union.mp hx' with h|h
    · exact Or.inl ⟨h,left h hy he⟩
    · exact Or.inr (Or.inl ⟨h,right h hy he⟩)
  · rcases mem_union.mp hy with hy'|hy'
    · rcases mem_union.mp hy' with h|h
      · exact Or.inr (Or.inr (Or.inl ⟨h,left h hx he.symm⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h,right h hx he.symm⟩))
    · obtain ⟨i,_,hi,rfl⟩ := (mem_corridorInterior p x).mp hx'
      obtain ⟨j,_,hj,rfl⟩ := (mem_corridorInterior p y).mp hy'
      exact False.elim (he.2 ⟨he.1,Or.inr (Or.inr (interior hi hj he.1))⟩)

/-- A shortest corridor partitions the vertex set into both ends, its
D−1 interior vertices, and the literal complement. -/
theorem actual_corridor_partition (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (hD : 0<p.length) :
    let I := corridorInterior p
    let U := (A∪B)∪I
    Disjoint A B ∧ Disjoint (A∪B) I ∧ I.card=p.length-1 ∧
      Uᶜ.card+A.card+B.card+(p.length-1)=Fintype.card V := by
  classical
  let I := corridorInterior p
  let U := (A∪B)∪I
  have ab : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb ↦ by
    have h := hmin _ ha _ hb
    rw [G.dist_self] at h; omega
  have ib : Disjoint (A∪B) I := by
    apply Finset.disjoint_left.mpr
    intro x hx hxi
    obtain ⟨i,hi,hD',rfl⟩ := (mem_corridorInterior p x).mp hxi
    rcases mem_union.mp hx with h|h
    · have a := (hmin _ h _ ht).trans (G.dist_le (p.drop i))
      rw [SimpleGraph.Walk.drop_length] at a; omega
    · have b := (hmin _ hs _ h).trans (G.dist_le (p.take i))
      rw [SimpleGraph.Walk.take_length] at b; omega
  have hp := p.isPath_of_length_eq_dist (le_antisymm (hmin s hs t ht) (G.dist_le p))
  have ic : I.card=p.length-1 := by
    change ((range (p.length-1)).image (fun i ↦ p.getVert (i+1))).card=_
    rw [Finset.card_image_of_injOn,Finset.card_range]
    intro i hi j hj eq
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have eq' : i+1=j+1 := hp.getVert_injOn (by change _≤_; omega) (by change _≤_; omega) eq
    omega
  have uc : U.card=A.card+B.card+I.card := by
    dsimp only [U]; rw [card_union_of_disjoint ib,card_union_of_disjoint ab]
  have count := U.card_compl_add_card
  exact ⟨ab,ib,ic,by omega⟩

private lemma corridorInterior_neighbors [DecidableRel G.Adj] (p : G.Walk s t)
    (hp : p.length=G.dist s t) (z : V) : ((corridorInterior p).filter (G.Adj z)).card≤3 := by
  classical
  let f := fun i : Fin (p.length+1) ↦ p.getVert i
  let L := univ.filter (fun i : Fin (p.length+1) ↦ G.Adj z (p.getVert i))
  have sub : (corridorInterior p).filter (G.Adj z) ⊆ L.image f := by
    intro w hw
    obtain ⟨hwi,hzw⟩ := mem_filter.mp hw
    obtain ⟨i,_,hi,he⟩ := (mem_corridorInterior p w).mp hwi
    let j : Fin (p.length+1) := ⟨i,by omega⟩
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he ▸ hzw⟩,he.symm⟩
  exact (card_le_card sub).trans (Finset.card_image_le.trans (shortest_neighborhood_card p hp z))

/-- The actual graph-theoretic hypotheses from canonical sealing and a
shortest A-to-B corridor imply the required full degree loss budget. -/
theorem actual_corridor_degree_budget [DecidableRel G.Adj] (A B : Finset V) (p : G.Walk s t)
    (hs : s∈A) (ht : t∈B) (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b)
    (hD : 3≤p.length) (u : ℕ)
    (hA : ∀ z∉A,(A.filter (G.Adj z)).card≤u) (hB : ∀ z∉B,(B.filter (G.Adj z)).card≤u) :
    let H := corridorSupportGraph A B p
    let r := ((A∪B)∪corridorInterior p)ᶜ.card
    (∑ x,G.degree x)≤(∑ x,H.degree x)+r*(r-1)+2*(r*(2*u+3))+4*u := by
  classical
  let I := corridorInterior p
  let U := (A∪B)∪I
  let O := Uᶜ
  let H := corridorSupportGraph A B p
  let R := corridorResidual G H
  let l := p.getVert 1
  let v := p.getVert (p.length-1)
  let T : Finset V := {l,v}
  have hp : p.length=G.dist s t := le_antisymm (hmin s hs t ht) (G.dist_le p)
  have hinj := (p.isPath_of_length_eq_dist hp).getVert_injOn
  have lne : l≠v := by
    intro eq
    have e : (1:ℕ)=p.length-1 := hinj (by change 1≤_;omega) (by change _≤_;omega) eq
    omega
  have lI : l∈I := (mem_corridorInterior p l).mpr ⟨1,by omega,by omega,rfl⟩
  have vI : v∈I := (mem_corridorInterior p v).mpr ⟨p.length-1,by omega,by omega,rfl⟩
  have lU : l∈U := mem_union_right _ lI
  have vU : v∈U := mem_union_right _ vI
  have htu : T⊆U := by
    intro z hz
    simp only [T,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have tc : T.card=2 := by simp [T,lne]
  obtain ⟨_,hdis,_,_⟩ := actual_corridor_partition A B p hs ht hmin (by omega)
  have notA {z} (hz : z∈I) : z∉A := fun h ↦ Finset.disjoint_left.mp hdis (mem_union_left _ h) hz
  have notB {z} (hz : z∈I) : z∉B := fun h ↦ Finset.disjoint_left.mp hdis (mem_union_right _ h) hz
  have contacts {x y : V} (hx : x∈U) (hy : y∈U) (e : R.Adj x y) :
      (x∈A ∧ y=l) ∨ (x∈B ∧ y=v) ∨ (y∈A ∧ x=l) ∨ (y∈B ∧ x=v) :=
    actual_extra_contacts A B p hs ht hmin hD hx hy e
  have htip : ∀ x∈U,∀ y∈U,R.Adj x y → x∈T ∨ y∈T := by
    intro x hx y hy e
    rcases contacts hx hy e with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [T]
  have oldcap (z) (hz : z∈T) : (U.filter (R.Adj z)).card≤u := by
    simp only [T,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · apply (card_le_card (t:=A.filter (G.Adj l)) _).trans (hA l (notA lI))
      intro y hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨?_,e.1⟩
      rcases contacts lU hy e with h|h|h|h
      · exact False.elim (notA lI h.1)
      · exact False.elim (notB lI h.1)
      · exact h.1
      · exact False.elim (lne h.2)
    · apply (card_le_card (t:=B.filter (G.Adj v)) _).trans (hB v (notB vI))
      intro y hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨?_,e.1⟩
      rcases contacts vU hy e with h|h|h|h
      · exact False.elim (notA vI h.1)
      · exact False.elim (notB vI h.1)
      · exact False.elim (lne h.2.symm)
      · exact h.1
  have outsidecap (z) (hz : z∈O) : (U.filter (R.Adj z)).card≤2*u+3 := by
    have nU : z∉U := Finset.mem_compl.mp hz
    have nA : z∉A := fun ha ↦ nU (mem_union_left _ (mem_union_left _ ha))
    have nB : z∉B := fun hb ↦ nU (mem_union_left _ (mem_union_right _ hb))
    let X := A.filter (G.Adj z)
    let Y := B.filter (G.Adj z)
    let Z := I.filter (G.Adj z)
    have sub : U.filter (R.Adj z) ⊆ (X∪Y)∪Z := by
      intro w hw
      obtain ⟨hwu,e⟩ := mem_filter.mp hw
      rcases mem_union.mp hwu with h|h
      · rcases mem_union.mp h with h|h
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,e.1⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,e.1⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨h,e.1⟩)
    have bound := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have xcap : X.card≤u := hA z nA
    have ycap : Y.card≤u := hB z nB
    have zcap : Z.card≤3 := corridorInterior_neighbors p hp z
    omega
  have budget := corridor_residual_degree_budget R O U T (by simp [O])
    (by simp [O]) htu htip (2*u+3) u outsidecap oldcap
  have degree := corridorResidual_degree G H (corridorSupportGraph_le A B p)
  change (∑ x,G.degree x)=(∑ x,H.degree x)+∑ x,R.degree x at degree
  change (∑ x,G.degree x)≤(∑ x,H.degree x)+O.card*(O.card-1)+2*(O.card*(2*u+3))+4*u
  rw [tc] at budget
  omega

/-- The remaining graph is literally the selected core, or an end has a
distinct second attachment. No isomorphism or pre-existing barbell assumed. -/
theorem actual_spanning_duplicate (A B : Finset V) (p : G.Walk s t)
    (hs : s∈A) (ht : t∈B) (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b)
    (hD : 3≤p.length) (hall : (A∪B)∪corridorInterior p=univ)
    (hneq : G≠corridorSupportGraph A B p) :
    (∃ z∈A,z≠s ∧ G.Adj z (p.getVert 1)) ∨
    (∃ z∈B,z≠t ∧ G.Adj z (p.getVert (p.length-1))) := by
  let H := corridorSupportGraph A B p
  let R := corridorResidual G H
  have exist : ∃ x y,R.Adj x y := by
    by_contra! h
    apply hneq
    apply le_antisymm _ (corridorSupportGraph_le A B p)
    intro x y hh
    by_contra nh
    exact h x y ⟨hh,nh⟩
  obtain ⟨x,y,he⟩ := exist
  have old (z) : z∈(A∪B)∪corridorInterior p := by rw [hall]; exact mem_univ z
  have left : H.Adj s (p.getVert 1) := by
    have edge := p.adj_getVert_succ (i:=0) (by omega)
    refine ⟨by simpa using edge,Or.inr (Or.inr ⟨0,by omega,Or.inl ⟨by simp,rfl⟩⟩)⟩
  have right : H.Adj t (p.getVert (p.length-1)) := by
    have endidx : p.length-1+1=p.length := by omega
    have edge := p.adj_getVert_succ (i:=p.length-1) (by omega)
    rw [endidx,SimpleGraph.Walk.getVert_length] at edge
    refine ⟨edge.symm,Or.inr (Or.inr ⟨p.length-1,by omega,Or.inr ⟨rfl,?_⟩⟩)⟩
    rw [endidx,SimpleGraph.Walk.getVert_length]
  rcases actual_extra_contacts A B p hs ht hmin hD (old x) (old y) he with
      ⟨inA,rfl⟩|⟨inB,rfl⟩|⟨inA,rfl⟩|⟨inB,rfl⟩
  · exact Or.inl ⟨x,inA,fun eq ↦ he.2 (by simpa only [eq] using left),he.1⟩
  · exact Or.inr ⟨x,inB,fun eq ↦ he.2 (by simpa only [eq] using right),he.1⟩
  · exact Or.inl ⟨y,inA,fun eq ↦ he.2 (by simpa only [eq] using left.symm),he.1.symm⟩
  · exact Or.inr ⟨y,inB,fun eq ↦ he.2 (by simpa only [eq] using right.symm),he.1.symm⟩

#print axioms actual_extra_contacts
#print axioms actual_corridor_partition
#print axioms actual_corridor_degree_budget
#print axioms actual_spanning_duplicate
end KiwiLean.S0007

````

## Uncompiled source: CorridorActualIsometry.lean

````lean
import KiwiLean.S0007.CorridorActualPartition
import KiwiLean.S0007.CorridorRelabel
import KiwiLean.S0007.ComponentResistances
import KiwiLean.S0007.BridgeInsertion

/-! Concrete coordinate labels for the old core, including every individual
interior path point. The map is a genuine bijection, not a dimension/cardinality
argument. The first-bridge network agrees on every old pair of vertices. -/
namespace KiwiLean.S0007
open Finset Electrical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : V}

/-- The actual labels used by the joined barbell network. -/
def corridorLabel (A B : Finset V) (p : G.Walk s t) (m : ℕ) : ((A⊕Fin (m+1))⊕B)→V :=
  Sum.elim (Sum.elim Subtype.val (fun j ↦ p.getVert (j.val+1))) Subtype.val

/-- The interior labels are the actual path vertices; the two ends retain
their actual vertex identities. Omitted labels are untouched. -/
theorem corridor_label_bijections (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2) :
    let U := (A∪corridorInterior p)∪B
    let L := (A⊕Fin (m+1))⊕B
    ∃ (old : L ≃ U) (all : (L⊕{v : V // v∉U}) ≃ V),
      (∀ i,(old i : V)=corridorLabel A B p m i) ∧
      (∀ i,all (.inl i)=corridorLabel A B p m i) ∧ ∀ z,all (.inr z)=z.val := by
  classical
  let I := corridorInterior p
  let U := (A∪I)∪B
  obtain ⟨ab,hI,_,_⟩ := actual_corridor_partition A B p hs ht hmin (by omega)
  have ai : Disjoint A I := by
    apply Finset.disjoint_left.mpr
    intro x hxa hxi
    exact Finset.disjoint_left.mp hI (mem_union_left _ hxa) hxi
  have aib : Disjoint (A∪I) B := by
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    rcases mem_union.mp hxa with h|h
    · exact Finset.disjoint_left.mp ab h hxb
    · exact Finset.disjoint_left.mp hI (mem_union_right _ hxb) h
  have path := p.isPath_of_length_eq_dist (le_antisymm (hmin s hs t ht) (G.dist_le p))
  let mid (j : Fin (m+1)) : I := ⟨p.getVert (j.val+1),(mem_corridorInterior p _).mpr
    ⟨j.val+1,by omega,by have := j.isLt; omega,rfl⟩⟩
  have inj : Function.Injective mid := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    have he := congrArg Subtype.val h
    have d : i.val+1=j.val+1 := path.getVert_injOn (by change _≤_;omega) (by change _≤_;omega) he
    apply Fin.ext; omega
  have sur : Function.Surjective mid := by
    intro z
    obtain ⟨i,hi,hi',he⟩ := (mem_corridorInterior p z).mp z.property
    let j : Fin (m+1) := ⟨i-1,by omega⟩
    refine ⟨j,Subtype.ext ?_⟩
    change p.getVert (i-1+1)=z.val
    rw [show i-1+1=i by omega]; exact he.symm
  let M := Equiv.ofBijective mid ⟨inj,sur⟩
  let F := ((Equiv.refl A).sumCongr M).trans (Equiv.Finset.union A I ai)
  let old := (F.sumCongr (Equiv.refl B)).trans (Equiv.Finset.union (A∪I) B aib)
  let all := (old.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (fun v : V ↦ v∈U))
  have coeold (i) : (old i : V)=corridorLabel A B p m i := by
    rcases i with (a|j)|b <;> rfl
  exact ⟨old,all,coeold,fun i ↦ coeold i,fun _ ↦ rfl⟩

private lemma core_left {A B : Finset V} (hA : G.IsClique (A : Set V)) (p : G.Walk s t) (a b : A) :
    (corridorSupportGraph A B p).Adj a b ↔ a≠b := by
  constructor
  · intro h eq; subst b; exact h.1.ne rfl
  · intro h
    have ne : a.val≠b.val := fun e ↦ h (Subtype.ext e)
    exact ⟨hA a.property b.property ne,Or.inl ⟨a.property,b.property⟩⟩

private lemma core_right {A B : Finset V} (hB : G.IsClique (B : Set V)) (p : G.Walk s t) (a b : B) :
    (corridorSupportGraph A B p).Adj a b ↔ a≠b := by
  constructor
  · intro h eq; subst b; exact h.1.ne rfl
  · intro h
    have ne : a.val≠b.val := fun e ↦ h (Subtype.ext e)
    exact ⟨hB a.property b.property ne,Or.inr (Or.inl ⟨a.property,b.property⟩)⟩

/-- Exact adjacency across the left and right bridge (not merely inclusion
for Rayleigh). In the middle we recover exactly the real path graph. -/
theorem corridor_core_adjacencies (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2) :
    let H := corridorSupportGraph A B p
    let P (i : Fin (m+1)) := p.getVert (i.val+1)
    (∀ a∈A,∀ b∈B,¬H.Adj a b) ∧
    (∀ a∈A,∀ i : Fin (m+1),H.Adj a (P i) ↔ a=s ∧ i=0) ∧
    (∀ b∈B,∀ i : Fin (m+1),H.Adj (P i) b ↔ i=Fin.last m ∧ b=t) ∧
    (∀ i j : Fin (m+1), H.Adj (P i) (P j) ↔ (SimpleGraph.pathGraph (m+1)).Adj i j) := by
  classical
  let H := corridorSupportGraph A B p
  let P (i : Fin (m+1)) := p.getVert (i.val+1)
  have hp := le_antisymm (hmin s hs t ht) (G.dist_le p)
  have path := (p.isPath_of_length_eq_dist hp).getVert_injOn
  have ineq {i j : ℕ} (hi : i≤p.length) (hj : j≤p.length) (e : p.getVert i=p.getVert j) : i=j :=
    path hi hj e
  have lpos {j : ℕ} (hj : j≤p.length) (ha : p.getVert j∈A) : j=0 := by
    have h := (hmin _ ha t ht).trans (G.dist_le (p.drop j))
    rw [SimpleGraph.Walk.drop_length] at h; omega
  have rpos {j : ℕ} (hj : j≤p.length) (hb : p.getVert j∈B) : j=p.length := by
    have h := (hmin s hs _ hb).trans (G.dist_le (p.take j))
    rw [SimpleGraph.Walk.take_length] at h; omega
  have middleA (i : Fin (m+1)) : P i∉A := by
    intro h
    have hi := i.isLt
    have h' := lpos (j:=i.val+1) (by omega) h
    omega
  have middleB (i : Fin (m+1)) : P i∉B := by
    intro h
    have hi := i.isLt
    have h' := rpos (j:=i.val+1) (by omega) h
    omega
  have step (i : ℕ) (hi : i<p.length) : H.Adj (p.getVert i) (p.getVert (i+1)) :=
    ⟨p.adj_getVert_succ hi,Or.inr (Or.inr ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩)⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha b hb he
    have h := hmin a ha b hb
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr he.1] at h; omega
  · intro a ha i
    have hi := i.isLt
    constructor
    · intro he
      rcases he.2 with h|h|⟨j,hj,h|h⟩
      · exact False.elim (middleA i h.2)
      · exact False.elim (middleB i h.2)
      · have hk := lpos hj.le (h.1 ▸ ha)
        have e := ineq (i:=i.val+1) (j:=j+1) (by omega) (by omega) h.2
        exact ⟨by simpa only [hk,SimpleGraph.Walk.getVert_zero] using h.1,by apply Fin.ext; change _=0;omega⟩
      · have hk := lpos (j:=j+1) (by omega) (h.2 ▸ ha)
        omega
    · rintro ⟨rfl,rfl⟩
      simpa only [P,Fin.val_zero,Nat.zero_add,SimpleGraph.Walk.getVert_zero] using step 0 (by omega)
  · intro b hb i
    have hi := i.isLt
    constructor
    · intro he
      rcases he.2 with h|h|⟨j,hj,h|h⟩
      · exact False.elim (middleA i h.1)
      · exact False.elim (middleB i h.1)
      · have hk := rpos (j:=j+1) (by omega) (h.2 ▸ hb)
        have e := ineq (i:=i.val+1) (j:=j) (by omega) hj.le h.1
        exact ⟨by apply Fin.ext;change _=m;omega,
          by simpa only [hk,SimpleGraph.Walk.getVert_length] using h.2⟩
      · have hk := rpos hj.le (h.1 ▸ hb)
        omega
    · rintro ⟨rfl,rfl⟩
      have h := step (m+1) (by omega)
      simpa only [P,Fin.val_last,show m+1+1=p.length by omega,SimpleGraph.Walk.getVert_length] using h
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    rw [SimpleGraph.pathGraph_adj]
    constructor
    · intro h
      have a := shortest_no_chord p hp (i.val+1) (j.val+1) (by omega) h.1
      have b := shortest_no_chord p hp (j.val+1) (i.val+1) (by omega) h.1.symm
      have n : i.val≠j.val := by
        intro e
        exact h.1.ne (congrArg (fun z : ℕ ↦ p.getVert (z+1)) e)
      omega
    · rintro (e|e)
      · have h := step (i.val+1) (by omega)
        change H.Adj (p.getVert (i.val+1)) (p.getVert (j.val+1))
        rwa [show i.val+1+1=j.val+1 by omega] at h
      · have h := (step (j.val+1) (by omega)).symm
        change H.Adj (p.getVert (i.val+1)) (p.getVert (j.val+1))
        rwa [show j.val+1+1=i.val+1 by omega] at h

section Conductance
variable {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]
private lemma joinLL (N : Network X) (K : Network Y) (a : X) (b : Y) (i j : X) :
    (unitJoin N K a b).c (.inl i) (.inl j)=N.c i j := rfl
private lemma joinRR (N : Network X) (K : Network Y) (a : X) (b : Y) (i j : Y) :
    (unitJoin N K a b).c (.inr i) (.inr j)=K.c i j := rfl
private lemma joinLR (N : Network X) (K : Network Y) (a : X) (b : Y) (i : X) (j : Y) :
    (unitJoin N K a b).c (.inl i) (.inr j)=if i=a ∧ j=b then 1 else 0 := rfl
private lemma joinRL (N : Network X) (K : Network Y) (a : X) (b : Y) (i : Y) (j : X) :
    (unitJoin N K a b).c (.inr i) (.inl j)=if i=b ∧ j=a then 1 else 0 := rfl

/-- The two-parenthesization switch is literal equality of every
conductance: useful for applying first-bridge certificates and the native
left-parenthesized joined barbell objective to the same actual graph. -/
theorem first_bridge_rebracket (A : Network X) (P : Network Y) (B : Network Z)
    (a : X) (u v : Y) (b : Z) (i j : X⊕(Y⊕Z)) :
    (unitJoin A (unitJoin P B v b) a (.inl u)).c i j =
      (insertMiddle A B P a b u v).c ((Equiv.sumAssoc X Y Z).symm i) ((Equiv.sumAssoc X Y Z).symm j) := by
  rcases i with i|(i|i) <;> rcases j with j|(j|j) <;>
    simp [insertMiddle,joinLL,joinRR,joinLR,joinRL]
end Conductance

/-- Subtype clique network with an explicit vertex to cover nonemptiness. -/
noncomputable def occupiedClique (S : Finset V) (x : S) : Network S := by
  letI : Nonempty S := ⟨x⟩
  exact completeNetwork S

private lemma occupiedClique_c (S : Finset V) (x i j : S) :
    (occupiedClique S x).c i j = if i≠j then 1 else 0 := rfl

abbrev corridorMiddle (m : ℕ) := ofGraph (SimpleGraph.pathGraph (m+1)) (SimpleGraph.connected_pathGraph_add_one m)

/-- The two clique vertex types are exactly the original sets, and each
of the m+1 middle indices is an actual distinct internal path vertex. -/
noncomputable def corridorJoined (A B : Finset V) (a : A) (b : B) (m : ℕ) :=
  insertMiddle (occupiedClique A a) (occupiedClique B b) (corridorMiddle m) a b 0 (Fin.last m)

/-- Every conductance of the bare joined network is exactly the corresponding
actual edge indicator on the original graph; there are no extra assumptions
on ignored terminal attachments or omitted vertices. -/
theorem corridor_joined_conductance (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2)
    (i j : (A⊕Fin (m+1))⊕B) :
    (corridorJoined A B ⟨s,hs⟩ ⟨t,ht⟩ m).c i j =
      if (corridorSupportGraph A B p).Adj (corridorLabel A B p m i) (corridorLabel A B p m j) then 1 else 0 := by
  classical
  let H := corridorSupportGraph A B p
  let P (i : Fin (m+1)) := p.getVert (i.val+1)
  obtain ⟨noAB,al,br,md⟩ := corridor_core_adjacencies A B p hs ht hmin m hD
  have la (a : A) (j : Fin (m+1)) : H.Adj (P j) a ↔ j=0 ∧ a=⟨s,hs⟩ := by
    rw [H.adj_comm,al a a.property]
    simp only [Subtype.ext_iff]; exact and_comm
  have ar (a : A) (j : Fin (m+1)) : H.Adj a (P j) ↔ a=⟨s,hs⟩ ∧ j=0 := by
    simpa only [Subtype.ext_iff] using al a a.property j
  have rb (b : B) (j : Fin (m+1)) : H.Adj b (P j) ↔ b=⟨t,ht⟩ ∧ j=Fin.last m := by
    rw [H.adj_comm,br b b.property]
    simp only [Subtype.ext_iff]; exact and_comm
  have fr (b : B) (j : Fin (m+1)) : H.Adj (P j) b ↔ j=Fin.last m ∧ b=⟨t,ht⟩ := by
    simpa only [Subtype.ext_iff] using br b b.property j
  have noBA (b : B) (a : A) : ¬ H.Adj b a := fun e ↦ noAB a a.property b b.property e.symm
  have middle (j k : Fin (m+1)) : (corridorMiddle m).c j k = if H.Adj (P j) (P k) then 1 else 0 := by
    change (if (SimpleGraph.pathGraph (m+1)).Adj j k then (1:ℝ) else 0)=_
    rw [md j k]
  rcases i with (i|i)|i <;> rcases j with (j|j)|j
  · change (occupiedClique A ⟨s,hs⟩).c i j=if H.Adj i j then 1 else 0
    rw [occupiedClique_c,core_left hsC]
  · change (if i=⟨s,hs⟩ ∧ j=0 then (1:ℝ) else 0)=if H.Adj i (P j) then 1 else 0
    rw [ar]
  · simp [corridorJoined,insertMiddle,joinLR,corridorLabel,noAB i i.property j j.property]
  · change (if i=0 ∧ j=⟨s,hs⟩ then (1:ℝ) else 0)=if H.Adj (P i) j then 1 else 0
    rw [la]
  · exact middle i j
  · change (if (Sum.inr i : A⊕Fin (m+1))=Sum.inr (Fin.last m) ∧ j=⟨t,ht⟩ then (1:ℝ) else 0)=
      if H.Adj (P i) j then 1 else 0
    simp only [Sum.inr.injEq,fr]
  · simp [corridorJoined,insertMiddle,joinRL,corridorLabel,noBA i j]
  · change (if i=⟨t,ht⟩ ∧ (Sum.inr j : A⊕Fin (m+1))=Sum.inr (Fin.last m) then (1:ℝ) else 0)=
      if H.Adj i (P j) then 1 else 0
    simp only [Sum.inr.injEq,rb]
  · change (occupiedClique B ⟨t,ht⟩).c i j=if H.Adj i j then 1 else 0
    rw [occupiedClique_c,core_right htC]

/-- The bijection extends to *all* original vertices, with uncovered
vertices represented by themselves. Old first-edge conductances pull back
exactly from H and monotonically from G. -/
theorem actual_first_edge_retyping [DecidableRel G.Adj] (A B : Finset V) (p : G.Walk s t)
    (hs : s∈A) (ht : t∈B) (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2) :
    let U := (A∪corridorInterior p)∪B
    let L := A⊕(Fin (m+1)⊕B)
    let J := unitJoin (occupiedClique A ⟨s,hs⟩)
      (unitJoin (corridorMiddle m) (occupiedClique B ⟨t,ht⟩) (Fin.last m) ⟨t,ht⟩)
      ⟨s,hs⟩ (.inl 0)
    ∃ e : (L⊕{v : V // v∉U})≃V,
      (∀ z,e (.inr z)=z.val) ∧ (∀ i j,J.c i j=
        if (corridorSupportGraph A B p).Adj (e (.inl i)) (e (.inl j)) then 1 else 0) ∧
      ∀ i j,J.c i j≤if G.Adj (e (.inl i)) (e (.inl j)) then 1 else 0 := by
  obtain ⟨_,all,_,hall,ho⟩ := corridor_label_bijections A B p hs ht hmin m hD
  let e := (((Equiv.sumAssoc A (Fin (m+1)) B).symm).sumCongr (Equiv.refl _)).trans all
  let J := unitJoin (occupiedClique A ⟨s,hs⟩)
    (unitJoin (corridorMiddle m) (occupiedClique B ⟨t,ht⟩) (Fin.last m) ⟨t,ht⟩)
    ⟨s,hs⟩ (.inl 0)
  have exactC (i j) : J.c i j=if (corridorSupportGraph A B p).Adj (e (.inl i)) (e (.inl j)) then 1 else 0 := by
    change J.c i j=if (corridorSupportGraph A B p).Adj
      (all (.inl ((Equiv.sumAssoc A (Fin (m+1)) B).symm i)))
      (all (.inl ((Equiv.sumAssoc A (Fin (m+1)) B).symm j))) then 1 else 0
    rw [hall,hall]
    exact (first_bridge_rebracket _ _ _ _ _ _ _ i j).trans
      (corridor_joined_conductance A B p hs ht hsC htC hmin m hD _ _)
  refine ⟨e,ho,exactC,fun i j ↦ ?_⟩
  rw [exactC]
  split_ifs with hh hh'
  all_goals first | norm_num | exact False.elim (hh' ((corridorSupportGraph_le A B p) hh))

/-- A concrete model graph, whose edges are exactly the positive
conductance pairs of the joined complete/path/complete unit network. -/
noncomputable def corridorJoinedGraph (A B : Finset V) (a : A) (b : B) (m : ℕ) :
    SimpleGraph ((A⊕Fin (m+1))⊕B) where
  Adj i j := i≠j ∧ 0<(corridorJoined A B a b m).c i j
  symm := ⟨fun i j h ↦ ⟨h.1.symm,(corridorJoined A B a b m).symm i j ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- If the corridor spans and the switch has eliminated extra edges, the
*original graph* is isomorphic to the concrete joined barbell, with every
path vertex sent to the specified geodesic position. The actual Kemeny
values agree at every choice of starting vertex. -/
theorem actual_spanning_barbell_isomorphism [Nontrivial V] [DecidableRel G.Adj]
    (hG : G.Connected) (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2)
    (hU : (A∪corridorInterior p)∪B=univ) (hcov : G=corridorSupportGraph A B p) :
    ∃ e : corridorJoinedGraph A B ⟨s,hs⟩ ⟨t,ht⟩ m ≃g G,
      (∀ i,e i=corridorLabel A B p m i) ∧
      ∀ i j,randomTarget (corridorJoined A B ⟨s,hs⟩ ⟨t,ht⟩ m) i=randomTarget (ofGraph G hG) j := by
  classical
  let U := (A∪corridorInterior p)∪B
  let J := corridorJoined A B ⟨s,hs⟩ ⟨t,ht⟩ m
  let L := (A⊕Fin (m+1))⊕B
  letI : Nontrivial L := ⟨⟨.inl (.inl ⟨s,hs⟩),.inr ⟨t,ht⟩,by simp⟩⟩
  obtain ⟨old,_,hold,_,_⟩ := corridor_label_bijections A B p hs ht hmin m hD
  have sur : Function.Surjective (Subtype.val : U→V) := by
    intro x
    exact ⟨⟨x,by change x∈(A∪corridorInterior p)∪B;rw [hU];exact mem_univ _⟩,rfl⟩
  let e := old.trans (Equiv.ofBijective (Subtype.val : U→V) ⟨Subtype.val_injective,sur⟩)
  have points (i) : e i=corridorLabel A B p m i := hold i
  have cs (i j) : J.c i j=if G.Adj (e i) (e j) then 1 else 0 := by
    rw [points,points]
    have he := corridor_joined_conductance A B p hs ht hsC htC hmin m hD i j
    by_cases h : G.Adj (corridorLabel A B p m i) (corridorLabel A B p m j)
    · have h' : (corridorSupportGraph A B p).Adj _ _ := hcov.le h
      simpa only [ite_eq_left h,ite_eq_left h'] using he
    · have h' : ¬(corridorSupportGraph A B p).Adj _ _ := fun hh ↦ h ((corridorSupportGraph_le A B p) hh)
      simpa only [ite_eq_right h,ite_eq_right h'] using he
  let iso : corridorJoinedGraph A B ⟨s,hs⟩ ⟨t,ht⟩ m ≃g G := {
    __ := e
    map_rel_iff' := by
      intro i j
      change G.Adj (e i) (e j) ↔ i≠j ∧ 0<J.c i j
      rw [cs]
      by_cases h : G.Adj (e i) (e j)
      · have d : i≠j := fun eq ↦ h.ne (congrArg e eq)
        simp [h,d]
      · simp [h] }
  exact ⟨iso,points,randomTarget_equiv_conductance J (ofGraph G hG) e cs⟩

/-- Transferring the actual clique vertex types to the original paper's
Fin-cardinal barbell, preserving the designated ports (not a cardinality-
only equality). The target is definitionally `positiveBarbell a b m`. -/
theorem corridor_joined_standard_labels (A B : Finset V) (s : A) (t : B) (a b m : ℕ)
    (ha : A.card=a+1) (hb : B.card=b+1) :
    let J := insertMiddle (completeNetwork (Fin (a+1))) (completeNetwork (Fin (b+1)))
      (corridorMiddle m) 0 0 0 (Fin.last m)
    ∃ e : ((A⊕Fin (m+1))⊕B) ≃ ((Fin (a+1)⊕Fin (m+1))⊕Fin (b+1)),
      e (.inl (.inl s))=.inl (.inl 0) ∧ e (.inr t)=.inr 0 ∧
      (∀ j,e (.inl (.inr j))=.inl (.inr j)) ∧
      ∀ i j,(corridorJoined A B s t m).c i j=J.c (e i) (e j) := by
  classical
  let ea₀ := Finset.equivFinOfCardEq (s:=A) ha
  let eb₀ := Finset.equivFinOfCardEq (s:=B) hb
  let ea := ea₀.trans (Equiv.swap (ea₀ s) 0)
  let eb := eb₀.trans (Equiv.swap (eb₀ t) 0)
  have ea0 : ea s=0 := by simp [ea]
  have eb0 : eb t=0 := by simp [eb]
  have ea_iff (i) : ea i=0 ↔ i=s := by rw [←ea0,ea.injective.eq_iff]
  have eb_iff (i) : eb i=0 ↔ i=t := by rw [←eb0,eb.injective.eq_iff]
  let e := (ea.sumCongr (Equiv.refl (Fin (m+1)))).sumCongr eb
  refine ⟨e,by simp [e,ea0],by simp [e,eb0],fun _ ↦ rfl,?_⟩
  have comp {q : ℕ} (i j : Fin (q+1)) : (completeNetwork (Fin (q+1))).c i j=
      if i≠j then 1 else 0 := rfl
  rintro ((i|i)|i) ((j|j)|j) <;>
    simp [corridorJoined,insertMiddle,e,joinLL,joinRR,joinLR,joinRL,occupiedClique_c,comp,ea_iff,eb_iff]

#print axioms corridor_label_bijections
#print axioms corridor_core_adjacencies
#print axioms first_bridge_rebracket
#print axioms corridor_joined_conductance
#print axioms actual_first_edge_retyping
#print axioms actual_spanning_barbell_isomorphism
#print axioms corridor_joined_standard_labels
end KiwiLean.S0007

````
