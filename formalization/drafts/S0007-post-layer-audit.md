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
    exact if_neg (fun h ↦ (hcover x hxU y hyU h).elim hxN hyN)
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
