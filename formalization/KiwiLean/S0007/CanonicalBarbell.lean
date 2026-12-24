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
