# S0007 final actual shape assembly source checkpoint

`ActualSealedEnds` and `GlobalSealedCorridor` have strict individual passes. `ActualMaxParameters` and `CanonicalBarbell` previously passed but are being replayed for source freshness. `CorridorFinalMargins`, `SealedExactShape`, and `ExactMaximizer` are the final source assembly and need current strict checks. The separate unrestricted asymptotic stability companion also remains; no whole-entry badge is claimed.

## ActualSealedEnds.lean

````lean
import KiwiLean.S0007.MaximizerTwoCorePath
import KiwiLean.S0007.NearCoreForcing

/-! No shape assumption: turn the two actual near-maximizer fibers into
sealed cliques by the quantitative edge-addition improvement argument. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- At each end the actual retained seed loses only 1800 sqrt n vertices,
is contained in a true clique, and every outsider has fewer than ceil(2 sqrt n)
neighbors in the whole seal. The two orientations use the same maximizing
graph, not a change of maximizer. -/
theorem actual_two_sealed_ends (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) {q : ℝ} {h : ℕ}
    (hq : 10^10≤q) (hn : (Fintype.card V:ℝ)=q^4)
    (hH : q^2≤h) (hH' : (h:ℝ)≤q^2+1) (hm : IsGlobalKemenyMaximizer G hc x)
    {L : Finset (heavyGraph G h).ConnectedComponent}
    {α β : (heavyGraph G h).ConnectedComponent} {u v : V} {p : G.Walk u v}
    (P0 : PhysicalCorePath G hc q h L α β p) :
    let A := clusterFiber G h α
    let B := clusterFiber G h β
    let P := pruned G A ⌈(Fintype.card V:ℝ)/20⌉₊
    let Q := pruned G B ⌈(Fintype.card V:ℝ)/20⌉₊
    let S := corridorSeal G P
    let T := corridorSeal G Q
    ((A.card:ℝ)-P.card≤1800*q^2 ∧ P⊆S ∧ G.IsClique (S:Set V) ∧
      (∀ a∈P,∀ y∈S,G.dist a y≤1) ∧ (∀ z∉S,(S.filter (G.Adj z)).card<⌈2*q^2⌉₊)) ∧
    ((B.card:ℝ)-Q.card≤1800*q^2 ∧ Q⊆T ∧ G.IsClique (T:Set V) ∧
      (∀ b∈Q,∀ y∈T,G.dist b y≤1) ∧ (∀ z∉T,(T.filter (G.Adj z)).card<⌈2*q^2⌉₊)) := by
  classical
  let n : ℝ := Fintype.card V
  let a := activeCellSizes G h
  let W := heavyCellWeights G h
  let A := clusterFiber G h α
  let B := clusterFiber G h β
  let M := volume (ofGraph G hc)
  let aL := ∑ i∈L,a i
  let aR := ∑ i∈Lᶜ,a i
  let k := ⌈2*q^2⌉₊
  have np : 0≤n := Nat.cast_nonneg _
  have qp : 0<q := by linarith only [hq]
  have hh : 0<h := by exact_mod_cast ((sq_pos_of_pos qp).trans_le hH)
  have kbd : 2*q^2≤(k:ℝ) := Nat.le_ceil _
  have al : 0≤aL := sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have ar : 0≤aR := sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have al' : aL≤335*n/1000 := P0.pair.left_side_upper.trans (by linarith only [np])
  have ar' : aR≤335*n/1000 := P0.pair.right_side_upper.trans (by linarith only [np])
  have la : 332*n/1000≤A.card := by
    change 332*n/1000≤((clusterFiber G h α).card:ℝ)
    rw [P0.left_card]
    exact (by linarith only [np] : 332*n/1000≤3329*n/10000).trans P0.pair.left_size_lower
  have lb : 332*n/1000≤B.card := by
    change 332*n/1000≤((clusterFiber G h β).card:ℝ)
    rw [P0.right_card]
    exact (by linarith only [np] : 332*n/1000≤3329*n/10000).trans P0.pair.right_size_lower
  have dfA : (A.card:ℝ)^2-W α≤90*q^6 := by
    change ((clusterFiber G h α).card:ℝ)^2-W α≤_
    rw [P0.left_card];exact P0.pair.left_missing
  have dfB : (B.card:ℝ)^2-W β≤90*q^6 := by
    change ((clusterFiber G h β).card:ℝ)^2-W β≤_
    rw [P0.right_card];exact P0.pair.right_missing
  obtain ⟨mb,wp⟩ := actual_degree_mass_caps G hc h L P0.weight_sq
  obtain ⟨mcap,wa⟩ := extracted_mass_caps hq hn hH' al ar al' ar' mb la dfA
  obtain ⟨_,wb⟩ := extracted_mass_caps hq hn hH' al ar al' ar' mb lb dfB
  have wa' := wa.trans (wp α)
  have wb' := wb.trans (wp β)
  have hmax : ∀ i j, randomTarget (ofGraph (G ⊔ SimpleGraph.edge i j)
      (hc.mono le_sup_left)) x≤randomTarget (ofGraph G hc) x := by
    intro i j
    exact hm (G ⊔ SimpleGraph.edge i j) _ (hc.mono le_sup_left)
  have leftForce := explicit_near_core_forcing G hc A B p P0.left_mem P0.right_mem
    P0.minimal x q h k hh hq hn hH hH' kbd mcap wb' P0.length_lower P0.omitted_le hmax
  have revlen : 332*n/1000≤p.reverse.length := by simpa only [SimpleGraph.Walk.length_reverse] using P0.length_lower
  have rightForce := explicit_near_core_forcing G hc B A p.reverse P0.right_mem P0.left_mem
    P0.reverse_minimal x q h k hh hq hn hH hH' kbd mcap wa' revlen P0.reverse_omitted_le hmax
  exact ⟨realized_pruned_seal G h α q hq hn la dfA leftForce,
    realized_pruned_seal G h β q hq hn lb dfB rightForce⟩

#print axioms actual_two_sealed_ends
end
end KiwiLean.S0007

````

## GlobalSealedCorridor.lean

````lean
import KiwiLean.S0007.ActualSealedEnds
import KiwiLean.S0007.SealedCorridorPath

/-! From actual global Kemeny maximality directly to a sealed, nearly
spanning two-clique geodesic in the same graph. The ends and the path are
constructed. No cut, seed, electrical comparison, or clique is an input. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- Canonical prune-and-seal of one heavy-edge component. -/
abbrev sealedHeavyCell (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℕ)
    (α : (heavyGraph G h).ConnectedComponent) : Finset V :=
  corridorSeal G (pruned G (clusterFiber G h α) ⌈(Fintype.card V:ℝ)/20⌉₊)

/-- The sealed endpoints are actual canonical seals of two distinct
heavy-fiber labels and the path lies in the actual maximizing graph. -/
theorem global_maximizer_has_canonical_sealed_corridor (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (hn : 10^40≤Fintype.card V)
    (hm : IsGlobalKemenyMaximizer G hc x) :
    let q := Real.sqrt (Real.sqrt (Fintype.card V:ℝ))
    let h := ⌈Real.sqrt (Fintype.card V:ℝ)⌉₊
    ∃ (α β : (heavyGraph G h).ConnectedComponent), α≠β ∧ ∃ (a b : V) (w : G.Walk a b),
      SealedCorridorData G q (sealedHeavyCell G h α) (sealedHeavyCell G h β) w := by
  classical
  let n : ℝ := Fintype.card V
  let q := Real.sqrt (Real.sqrt n)
  let h := ⌈Real.sqrt n⌉₊
  obtain ⟨hq,hN,hh,hh',_⟩ := canonical_kemeny_scale (show 10^40≤(Fintype.card V:ℝ) by exact_mod_cast hn)
  obtain ⟨T,dec,rest⟩ := global_maximizer_has_two_core_path G hc x hn hm
  let : DecidableRel T.Adj := dec
  obtain ⟨e,α,β,u,v,p,_,_,_,phys⟩ := rest
  let C := clusterFiber G h α
  let D := clusterFiber G h β
  let P := pruned G C ⌈n/20⌉₊
  let Q := pruned G D ⌈n/20⌉₊
  let A := sealedHeavyCell G h α
  let B := sealedHeavyCell G h β
  obtain ⟨⟨lc,ls,lcl,ln,lo⟩,⟨rc,rs,rcl,rn,ro⟩⟩ := actual_two_sealed_ends G hc x hq hN hh hh' hm phys
  have psub : P⊆C := Finset.filter_subset _ _
  have qsub : Q⊆D := Finset.filter_subset _ _
  obtain ⟨a,b,w,_,hw⟩ := splice_sealed_corridor G hc hq hN phys P Q A B psub qsub lc rc ls rs lcl rcl ln rn lo ro
  exact ⟨α,β,phys.pair.distinct,a,b,w,hw⟩

/-- Convenient geometric endpoint for the exact switching inequalities.
The two large sealed cliques, true shortest geodesic, and exceptional
set all live on the original vertex type. -/
theorem global_maximizer_has_sealed_corridor (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (hn : 10^40≤Fintype.card V)
    (hm : IsGlobalKemenyMaximizer G hc x) :
    ∃ (A B : Finset V) (a b : V) (w : G.Walk a b),
      SealedCorridorData G (Real.sqrt (Real.sqrt (Fintype.card V:ℝ))) A B w := by
  obtain ⟨α,β,_,a,b,w,hp⟩ := global_maximizer_has_canonical_sealed_corridor G hc x hn hm
  exact ⟨_,_,a,b,w,hp⟩

#print axioms global_maximizer_has_canonical_sealed_corridor
#print axioms global_maximizer_has_sealed_corridor
end
end KiwiLean.S0007

````

## CanonicalBarbell.lean

````lean
import KiwiLean.S0007.ActualMaxParameters

/-! Concrete, single isomorphism representative at each sufficiently large
order. The graph on its fixed labels really has the conductances of the two
joined complete graphs and path. Finite attainment makes uniqueness nonvacuous. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped Classical

/-- The actual ordered model with two (a+1)-cliques and m+1 internal vertices. -/
def balancedBareGraph (a m : ℕ) : SimpleGraph ((Fin (a+1)⊕Fin (m+1))⊕Fin (a+1)) where
  Adj i j := i≠j ∧ 0<(positiveBarbell a a m).c i j
  symm := ⟨fun i j h ↦ ⟨h.1.symm,(positiveBarbell a a m).symm i j ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Exact representative: two floor((n+1)/3)-cliques and the path of
n−2*floor((n+1)/3)+1 edges. Subtractions are saturated only at small n,
which is never in the exact extremal theorem. -/
abbrev canonicalKemenyGraph (n : ℕ) := balancedBareGraph ((n+1)/3-1) (n-2*((n+1)/3)-1)

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- Simultaneous fixed-vertex graph existence and attained maximum, with a
specified starting vertex. The connected candidate family is nonempty. -/
theorem exists_global_kemeny_maximizer (x : V) :
    ∃ (G : SimpleGraph V) (dG : DecidableRel G.Adj) (hG : G.Connected),
      @IsGlobalKemenyMaximizer V _ _ G dG hG x := by
  classical
  let C := (univ : Finset (SimpleGraph V)).filter (·.Connected)
  let val (G : SimpleGraph V) : ℝ := if h : G.Connected then randomTarget (ofGraph G h) x else 0
  have ne : C.Nonempty := ⟨⊤,mem_filter.mpr ⟨mem_univ _,SimpleGraph.connected_top⟩⟩
  obtain ⟨G,hG,hbest⟩ := Finset.exists_max_image C val ne
  have hc : G.Connected := (mem_filter.mp hG).2
  refine ⟨G,Classical.decRel _,hc,?_⟩
  intro H dH hH
  have hin : H∈C := mem_filter.mpr ⟨mem_univ _,hH⟩
  have win := hbest H hin
  simp only [val,dite_eq_left hH,dite_eq_left hc] at win
  have de : dH=Classical.decRel H.Adj := Subsingleton.elim _ _
  subst dH; exact win

/-- Given the literal spanning and bare-edge conclusions of the switches,
the original graph is isomorphic to the *same* graph for every maximizer
on this n. This gives uniqueness, not just numerical equality. -/
theorem bare_spanning_maximizer_iso_canonical (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (x : V) (hm : IsGlobalKemenyMaximizer G hG x)
    (hn : 1000000≤Fintype.card V) (A B : Finset V) {s t : V} (p : G.Walk s t)
    (hs : s∈A) (ht : t∈B) (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2)
    (hU : (A∪corridorInterior p)∪B=univ) (hcov : G=corridorSupportGraph A B p) :
    Nonempty (canonicalKemenyGraph (Fintype.card V) ≃g G) := by
  classical
  obtain ⟨eqAB,hA,hsize,_⟩ := bare_spanning_maximizer_parameters G hG x hm hn A B p hs ht
    hsC htC hmin m hD hU hcov
  let n := Fintype.card V
  let a := (n+1)/3-1
  have pA : 0<A.card := Finset.card_pos.mpr ⟨s,hs⟩
  have ha : A.card=a+1 := by dsimp [a,n]; omega
  have hb : B.card=a+1 := eqAB.symm.trans ha
  have hi : n-2*((n+1)/3)-1=m := by dsimp [n]; omega
  obtain ⟨iso,_,_⟩ := actual_spanning_barbell_isomorphism hG A B p hs ht hsC htC hmin m hD hU hcov
  let s' : A := ⟨s,hs⟩
  let t' : B := ⟨t,ht⟩
  obtain ⟨e,_,_,_,ce⟩ := corridor_joined_standard_labels A B s' t' a a m ha hb
  let f : corridorJoinedGraph A B s' t' m ≃g balancedBareGraph a m := {
    __ := e
    map_rel_iff' := by
      intro i j
      change (e i≠e j ∧ 0<(positiveBarbell a a m).c (e i) (e j)) ↔
        i≠j ∧ 0<(corridorJoined A B s' t' m).c i j
      rw [←ce i j,e.injective.ne_iff] }
  change Nonempty (balancedBareGraph a (n-2*((n+1)/3)-1) ≃g G)
  rw [hi]; exact ⟨f.symm.trans iso⟩

#print axioms exists_global_kemeny_maximizer
#print axioms bare_spanning_maximizer_iso_canonical
end
end KiwiLean.S0007

````

## ActualMaxParameters.lean

````lean
import KiwiLean.S0007.BarbellObjective
import KiwiLean.S0007.MaximizerBestCut
import KiwiLean.S0007.CorridorActualIsometry

/-! Passing from the exact graph switch conclusion to the forced integer
orders in the recognized graph itself. The competitors range over the
original vertex type, not a numerically equally large graph class. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- A genuine global maximizer with a realized barbell value beats *every*
parameter triple on its own vertex type, even if the vertex type is not `Fin n`. -/
theorem realized_maximizer_parameters (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (a b I : ℕ) (ha : 0<a) (hb : 0<b)
    (hsize : a+b+I=Fintype.card V) (hn : 1000000≤Fintype.card V)
    (hval : randomTarget (ofGraph G hc) x=objective a b I) (hm : IsGlobalKemenyMaximizer G hc x) :
    a=b ∧ a=(Fintype.card V+1)/3 := by
  classical
  suffices hx : BarbellMax a b I by
    simpa only [hsize] using maximizing_parameters_eventual a b I ha hb (by omega) hx
  intro u v J hu hv hcomp
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  let n := (u+1)+(v+1)+J
  have en : Fintype.card V=n := by dsimp [n]; omega
  let e : V≃Fin n := (Fintype.equivFin V).trans (finCongr en)
  let : Nontrivial (Fin n) := ⟨⟨e (Classical.choose (exists_pair_ne V)),
    e (Classical.choose (Classical.choose_spec (exists_pair_ne V))),
    fun eq ↦ (Classical.choose_spec (Classical.choose_spec (exists_pair_ne V))) (e.injective eq)⟩⟩
  obtain ⟨H,dH,hH,hK⟩ := barbell_parameter_realization u v J
  let : DecidableRel H.Adj := dH
  let T := H.comap e
  let dT : DecidableRel T.Adj := Classical.decRel _
  let : DecidableRel T.Adj := dT
  let iso : T ≃g H := SimpleGraph.Iso.comap e H
  have ht := iso.connected_iff.mpr hH
  calc _ = randomTarget (@ofGraph _ _ _ H dH hH) (e x) := by simpa only [Nat.cast_succ] using (hK (e x)).symm
       _ = randomTarget (@ofGraph _ _ _ T dT ht) x := (randomTarget_graphIso T H ht hH iso x (e x)).symm
       _ ≤ randomTarget (ofGraph G hc) x := hm T dT ht
       _ = _ := hval

/-- The selected spanning bare corridor on the true graph has exactly the
optimal two clique orders, and its Kemeny constant equals the actual
polynomial value for its orders and its number of genuine interior vertices. -/
theorem bare_spanning_maximizer_parameters (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (x : V) (hm : IsGlobalKemenyMaximizer G hG x)
    (hn : 1000000≤Fintype.card V) (A B : Finset V) {s t : V} (p : G.Walk s t)
    (hs : s∈A) (ht : t∈B) (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2)
    (hU : (A∪corridorInterior p)∪B=univ) (hcov : G=corridorSupportGraph A B p) :
    A.card=B.card ∧ A.card=(Fintype.card V+1)/3 ∧
      A.card+B.card+(m+1)=Fintype.card V ∧
        randomTarget (ofGraph G hG) x=objective (A.card:ℝ) (B.card:ℝ) ((m:ℝ)+1) := by
  classical
  let s' : A := ⟨s,hs⟩
  let t' : B := ⟨t,ht⟩
  let L := (A ⊕ Fin (m+1))⊕B
  let : Nontrivial L := ⟨⟨.inl (.inl s'),.inr t',by simp⟩⟩
  obtain ⟨iso,_,hval⟩ := actual_spanning_barbell_isomorphism hG A B p hs ht hsC htC hmin m hD hU hcov
  have hcard : A.card+B.card+(m+1)=Fintype.card V := by
    have he := Fintype.card_congr iso.toEquiv
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using he
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨s,hs⟩).ne'
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨t,ht⟩).ne'
  obtain ⟨e,_,_,_,ce⟩ := corridor_joined_standard_labels A B s' t' a b m ha hb
  let J := corridorJoined A B s' t' m
  let u : L := .inl (.inl s')
  let S := (Fin (a+1)⊕Fin (m+1))⊕Fin (b+1)
  let : Nontrivial S := ⟨⟨.inl (.inl 0),.inr 0,by simp⟩⟩
  have W := randomTarget_equiv_conductance J (positiveBarbell a b m) e ce u (e u)
  have obj : randomTarget (ofGraph G hG) x=objective (A.card:ℝ) (B.card:ℝ) ((m+1:ℕ):ℝ) := by
    rw [← hval u x]
    refine W.trans ?_
    rw [ha,hb]; simpa only [Nat.cast_succ] using positive_barbell_objective a b m (e u)
  obtain ⟨c,d⟩ := realized_maximizer_parameters G hG x A.card B.card (m+1)
    (Finset.card_pos.mpr ⟨s,hs⟩) (Finset.card_pos.mpr ⟨t,ht⟩) hcard hn obj hm
  exact ⟨c,d,hcard,by simpa only [Nat.cast_succ] using obj⟩

#print axioms bare_spanning_maximizer_parameters
end
end KiwiLean.S0007

````

## ExactMaximizer.lean

````lean
import KiwiLean.S0007.GlobalSealedCorridor
import KiwiLean.S0007.SealedExactShape
import KiwiLean.S0007.CanonicalBarbell

/-! Exact eventual simple-graph Kemeny maximizer. Every competitor is a
connected simple graph on the very same finite vertex type. The conclusion
identifies the exact edges, the equal clique orders, and the canonical graph
up to a genuine graph isomorphism. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- Every actual maximizing connected simple graph on a fixed vertex type
of sufficiently large order is the specified bare barbell. -/
theorem eventual_exact_barbell_maximizer (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (hn : 10^40≤Fintype.card V)
    (hm : IsGlobalKemenyMaximizer G hc x) :
    ∃ (A B : Finset V) (a b : V) (p : G.Walk a b),
      a∈A ∧ b∈B ∧ G.IsClique (A:Set V) ∧ G.IsClique (B:Set V) ∧
      Disjoint A B ∧ (∀ i∈A,∀ j∈B,p.length≤G.dist i j) ∧
      (A∪corridorInterior p)∪B=univ ∧ G=corridorSupportGraph A B p ∧
      A.card=(Fintype.card V+1)/3 ∧ B.card=(Fintype.card V+1)/3 ∧
      p.length=Fintype.card V-2*((Fintype.card V+1)/3)+1 ∧
      Nonempty (canonicalKemenyGraph (Fintype.card V) ≃g G) := by
  classical
  let q := Real.sqrt (Real.sqrt (Fintype.card V:ℝ))
  obtain ⟨_,hq,_,_,_⟩ := canonical_kemeny_scale
    (show 10^40≤(Fintype.card V:ℝ) by exact_mod_cast hn)
  obtain ⟨A,B,a,b,p,S⟩ := global_maximizer_has_sealed_corridor G hc x hn hm
  obtain ⟨span,bare⟩ := sealed_corridor_spanning_bare G hc x hm hn q hq A B p S
  let m := p.length-2
  have MD : p.length=m+2 := by dsimp [m];have := S.length_three;omega
  have hn' : 1000000≤Fintype.card V := by omega
  obtain ⟨eqorders,order,count,_⟩ := bare_spanning_maximizer_parameters G hc x hm hn' A B p
    S.left_mem S.right_mem S.left_clique S.right_clique S.minimal m MD span bare
  have iso := bare_spanning_maximizer_iso_canonical G hc x hm hn' A B p
    S.left_mem S.right_mem S.left_clique S.right_clique S.minimal m MD span bare
  refine ⟨A,B,a,b,p,S.left_mem,S.right_mem,S.left_clique,S.right_clique,S.endpoints_disjoint,
    S.minimal,span,bare,order,eqorders.symm.trans order,?_,iso⟩
  omega

/-- Attainment plus the actual isomorphism statement establish existence
and uniqueness of the same extremal graph for every sufficiently large n;
the location of the starting vertex is arbitrary. -/
theorem eventual_exact_barbell_unique (x : V) (hn : 10^40≤Fintype.card V) :
    (∃ (G : SimpleGraph V) (dG : DecidableRel G.Adj) (hc : G.Connected),
      @IsGlobalKemenyMaximizer V _ _ G dG hc x ∧ Nonempty (canonicalKemenyGraph (Fintype.card V) ≃g G)) ∧
    ∀ (G : SimpleGraph V) (dG : DecidableRel G.Adj) (hc : G.Connected),
      @IsGlobalKemenyMaximizer V _ _ G dG hc x → Nonempty (canonicalKemenyGraph (Fintype.card V) ≃g G) := by
  classical
  have every (G : SimpleGraph V) (dG : DecidableRel G.Adj) (hc : G.Connected)
      (hm : @IsGlobalKemenyMaximizer V _ _ G dG hc x) : Nonempty (canonicalKemenyGraph (Fintype.card V) ≃g G) := by
    let : DecidableRel G.Adj := dG
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,iso⟩ := eventual_exact_barbell_maximizer G hc x hn hm
    exact iso
  refine ⟨?_,every⟩
  obtain ⟨G,dG,hc,hm⟩ := exists_global_kemeny_maximizer x
  exact ⟨G,dG,hc,hm,every G dG hc hm⟩

#print axioms eventual_exact_barbell_maximizer
#print axioms eventual_exact_barbell_unique
end
end KiwiLean.S0007

````

## CorridorFinalMargins.lean

````lean
import KiwiLean.S0007.CorridorMarginArithmetic

/-! No electrical or switching margin is assumed: actual clique sizes,
actual omitted vertex count, and the two genuine outsider-neighbor caps
supply both strict comparison tests. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical KiwiLean.S0001
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} {s t : V}

omit [Nontrivial V] in
lemma graph_volume_order_bound (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    volume (ofGraph G hG)≤(Fintype.card V:ℝ)^2 := by
  change (∑i,degreeMass (ofGraph G hG) i)≤_
  simp_rw [graph_degreeMass]
  calc
    _ ≤ ∑_i : V,(Fintype.card V:ℝ) := Finset.sum_le_sum fun i _ ↦ by
      exact_mod_cast (G.degree_lt_card_verts i).le
    _ = _ := by simp [pow_two]

lemma graph_two_K_bound (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (x : V) :
    2*randomTarget (ofGraph G hG) x≤(Fintype.card V:ℝ)*volume (ofGraph G hG) := by
  let N := ofGraph G hG
  let d := degreeMass N
  have bound := weightSum_bounded (degreeMass_nonneg N) (degreeMass_nonneg N)
    (fun i j ↦ (resistance_lt_card G hG i j).le)
  rw [kemeny_eq_weighted_resistance]
  change 2*(weightSum d d (resistance N)/2/volume N)≤(Fintype.card V:ℝ)*volume N
  rw [show 2*(weightSum d d (resistance N)/2/volume N)=weightSum d d (resistance N)/volume N by ring]
  exact (div_le_iff₀ (volume_pos N)).mpr bound

omit [Fintype V] [Nontrivial V] in
lemma occupied_clique_volume (A : Finset V) (a : A) :
    volume (occupiedClique A a)=(A.card:ℝ)*(A.card-1:ℝ) := by
  let : Nonempty A := ⟨a⟩
  have ap : 1≤A.card := Finset.card_pos.mpr ⟨a,a.property⟩
  change volume (completeNetwork A)=_
  unfold volume weightMass completeNetwork
  simp_rw [graph_degreeMass,SimpleGraph.complete_graph_degree]
  simp [Nat.cast_sub ap]
  ring

private lemma split_masses {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A : Network X) (B : Network Y) (a : X) (b : Y) :
    let J := unitJoin A B a b
    let L := leftVertices X Y
    massOn (degreeMass J) L=volume A+1 ∧ massOn (degreeMass J) Lᶜ=volume B+1 := by
  classical
  constructor <;> unfold massOn weightMass onSet <;> rw [Fintype.sum_sum_type] <;>
    simp [leftVertices,join_unit_degree_left,join_unit_degree_right,Finset.sum_add_distrib,
      Cut.cutDelta,volume,weightMass]

private lemma large_side_volume (n a : ℝ) (hn : 20≤n) (ha : n/4≤a) : n^2/20≤a*(a-1) := by
  have H := mul_le_mul ha (show n/5≤a-1 by linarith) (show 0≤n/5 by linarith) (show 0≤a by linarith)
  nlinarith only [H]

/-- Every margin in the two final switches follows from actual graph
data. t is sqrt n (it may equivalently be supplied as q^2 with q^4=n).
One-quarter sizes suffice; .332n is more than required. -/
theorem actual_corridor_switch_margins [DecidableRel G.Adj] (hG : G.Connected)
    (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hAC : G.IsClique (A : Set V)) (hBC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2) (hD' : 3≤p.length)
    (T : ℝ) (hT : 0≤T) (hTs : T^2=(Fintype.card V:ℝ)) (hn : 10^40≤Fintype.card V)
    (hsA : (Fintype.card V:ℝ)/4≤A.card) (hsB : (Fintype.card V:ℝ)/4≤B.card)
    (hO : (((A∪corridorInterior p)∪B)ᶜ.card:ℝ)≤4260*T)
    (hA : ∀ z∉A,(A.filter (G.Adj z)).card<⌈2*T⌉₊)
    (hB : ∀ z∉B,(B.filter (G.Adj z)).card<⌈2*T⌉₊) :
    let r := ((A∪corridorInterior p)∪B)ᶜ.card
    (0<r → InsertionMargin hG A B ⟨s,hs⟩ ⟨t,ht⟩ m r) ∧
    (r=0 → DuplicateMargin hG A B ⟨s,hs⟩ ⟨t,ht⟩ m) := by
  classical
  let n : ℝ := Fintype.card V
  let a : A := ⟨s,hs⟩
  let b : B := ⟨t,ht⟩
  let W := Fin (m+1)⊕B
  let J := corridorSplit A B a b m
  let L := leftVertices A W
  let M := volume (ofGraph G hG)
  let r := ((A∪corridorInterior p)∪B)ᶜ.card
  let u := ⌈2*T⌉₊
  let : Nontrivial (A⊕W) := ⟨⟨.inl a,.inr (.inr b),by simp⟩⟩
  have hnR : (10:ℝ)^40≤n := by dsimp only [n];exact_mod_cast hn
  have npos : 0<n := by linarith only [hnR]
  have Tlarge : 1≤T := by
    by_contra! h
    have H := mul_nonneg (sub_nonneg.mpr h.le) (show 0≤1+T by positivity)
    change T^2=n at hTs
    nlinarith only [H,hTs,hnR]
  have ucap : (u:ℝ)≤3*T := by
    have H := Nat.ceil_lt_add_one (a:=2*T) (by positivity)
    change (↑⌈2*T⌉₊:ℝ)≤3*T
    linarith only [H,Tlarge]
  have rn : (r:ℝ)≤n := by dsimp only [r,n];exact_mod_cast Finset.card_le_univ ((A∪corridorInterior p)∪B)ᶜ
  have oldcc : (Fintype.card (A⊕W):ℝ)≤n := by
    obtain ⟨e,_,_,_,_⟩ := corridor_label_bijections A B p hs ht hmin m hD
    have h := Fintype.card_congr (((Equiv.sumAssoc A (Fin (m+1)) B).symm).trans e)
    rw [Fintype.card_coe] at h
    dsimp only [W,n]
    exact_mod_cast h.trans_le (Finset.card_le_univ _)
  have oldpos := volume_pos J
  obtain ⟨H,dH,hH,he⟩ := simpleUnit_realization J (corridor_split_simple A B a b m)
  let : DecidableRel H.Adj := dH
  have vJ := graph_volume_order_bound H hH
  have kJ := graph_two_K_bound H hH (.inl a)
  rw [he] at vJ kJ
  have vj : volume J≤n^2 := vJ.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) oldcc 2)
  have kj : 2*randomTarget J (.inl a)≤n^3 := by
    have h := mul_le_mul oldcc vj oldpos.le npos.le
    nlinarith only [h,kJ]
  have sides := split_masses (occupiedClique A a) (corridorRight B b m) a (.inl 0)
  have leA := large_side_volume n A.card (by linarith only [hnR]) hsA
  have leB := large_side_volume n B.card (by linarith only [hnR]) hsB
  have wA : n^2/20≤massOn (degreeMass J) L := by
    rw [sides.1,occupied_clique_volume];linarith only [leA]
  have wB : n^2/20≤massOn (degreeMass J) Lᶜ := by
    have pos : 0≤volume (corridorMiddle m) := by rw [show volume (corridorMiddle m)=2*(m:ℝ) from path_volume m];positivity
    rw [sides.2,corridorRight,join_unit_volume,occupied_clique_volume];linarith only [leB,pos]
  have vol := electrical_volume_equiv_conductance J (corridorJoined A B a b m)
    (Equiv.sumAssoc A (Fin (m+1)) B).symm (first_bridge_rebracket _ _ _ _ _ _ _)
  have degree := actual_electrical_volume_budget hG A B p hs ht hAC hBC hmin m hD hD'
    u (fun z hz ↦ (hA z hz).le) (fun z hz ↦ (hB z hz).le)
  have degrees : M-volume J≤((r*(r-1)+2*(r*(2*u+3))+4*u:ℕ):ℝ) := by
    have eq : (A∪B)∪corridorInterior p=(A∪corridorInterior p)∪B := Finset.union_right_comm _ _ _
    dsimp only [r,M]; rw [vol];simpa only [eq] using degree
  have rd : ((r-1:ℕ):ℝ)≤r := by exact_mod_cast Nat.sub_le r 1
  push_cast at degrees
  have dg : M-volume J≤(r:ℝ)^2+2*r*(2*u+3)+4*u := by
    nlinarith only [degrees,mul_le_mul_of_nonneg_left rd (Nat.cast_nonneg r)]
  have out := corridor_margin_arithmetic n T r u M (volume J) (randomTarget J (.inl a))
    (massOn (degreeMass J) L) (massOn (degreeMass J) Lᶜ) hnR hT hTs (Nat.cast_nonneg r) hO rn ucap
    (volume_pos _) (graph_volume_order_bound G hG) oldpos.le vj kj wA wB dg
  exact ⟨fun h ↦ out.1 (by exact_mod_cast h),fun h ↦ out.2 (by exact_mod_cast h)⟩

#print axioms graph_two_K_bound
#print axioms actual_corridor_switch_margins
end
end KiwiLean.S0007

````

## SealedExactShape.lean

````lean
import KiwiLean.S0007.CorridorFinalMargins
import KiwiLean.S0007.SealedCorridorPath

/-! Exact graph recognition from the sealed corridor of a true maximizer.
Neither the graph's shape, the two local switch inequalities, nor the
existence of a third-party comparator is assumed. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {s t : V}

/-- A sealed corridor in the fixed-vertex maximizing graph must span and
be bare; no arbitrary residual vertex or extra terminal edge survives. -/
theorem sealed_corridor_spanning_bare (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (x : V) (hm : IsGlobalKemenyMaximizer G hG x)
    (hn : 10^40≤Fintype.card V) (q : ℝ) (hq : (Fintype.card V:ℝ)=q^4)
    (A B : Finset V) (p : G.Walk s t) (h : SealedCorridorData G q A B p) :
    (A∪corridorInterior p)∪B=univ ∧ G=corridorSupportGraph A B p := by
  let m := p.length-2
  have hD : p.length=m+2 := by dsimp [m];have := h.length_three;omega
  have Ts : (q^2)^2=(Fintype.card V:ℝ) := by rw [hq];ring
  have npos := Nat.cast_nonneg (α:=ℝ) (Fintype.card V)
  have sizeA : (Fintype.card V:ℝ)/4≤A.card := by linarith only [h.left_large,npos]
  have sizeB : (Fintype.card V:ℝ)/4≤B.card := by linarith only [h.right_large,npos]
  have margin := actual_corridor_switch_margins hG A B p h.left_mem h.right_mem h.left_clique
    h.right_clique h.minimal m hD h.length_three (q^2) (sq_nonneg _) Ts hn sizeA sizeB h.omitted_le
    h.left_outsiders h.right_outsiders
  have cover := actual_maximizer_no_omissions hG x hm A B p h.left_mem h.right_mem h.left_clique
    h.right_clique h.minimal m hD margin.1
  have e0 : ((A∪corridorInterior p)∪B)ᶜ.card=0 := by simp [cover]
  have cover' : (B∪corridorInterior p.reverse)∪A=univ := by
    simpa only [corridor_interior_reverse,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using cover
  have e0' : ((B∪corridorInterior p.reverse)∪A)ᶜ.card=0 := by simp [cover']
  have min' (b) (hb : b∈B) (a) (ha : a∈A) : p.reverse.length≤G.dist b a := by
    rw [SimpleGraph.Walk.length_reverse,SimpleGraph.dist_comm];exact h.minimal a ha b hb
  have rev := actual_corridor_switch_margins hG B A p.reverse h.right_mem h.left_mem h.right_clique
    h.left_clique min' m (by simpa only [SimpleGraph.Walk.length_reverse] using hD)
    (by simpa only [SimpleGraph.Walk.length_reverse] using h.length_three) (q^2) (sq_nonneg _) Ts
    hn sizeB sizeA (by rw [e0']; positivity) h.right_outsiders h.left_outsiders
  exact ⟨cover,actual_maximizer_no_extra_attachment hG x hm A B p h.left_mem h.right_mem h.left_clique
    h.right_clique h.minimal m hD h.length_three cover (margin.2 e0) (rev.2 e0')⟩

#print axioms sealed_corridor_spanning_bare
end
end KiwiLean.S0007

````
