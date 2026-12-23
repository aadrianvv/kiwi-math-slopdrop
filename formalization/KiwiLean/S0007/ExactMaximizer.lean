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

omit [Nontrivial V] in
/-- Conversely each copy of the canonical graph is maximal on its own
vertex set. The isomorphism need not fix x: `randomTarget_graphIso`
transports K at independently chosen starting vertices. -/
theorem eventual_exact_barbell_iff (G : SimpleGraph V) [dG : DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (hn : 10^40≤Fintype.card V) :
    IsGlobalKemenyMaximizer G hc x ↔ Nonempty (canonicalKemenyGraph (Fintype.card V) ≃g G) := by
  classical
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨attain,necessary⟩ := eventual_exact_barbell_unique x hn
  refine ⟨necessary G dG hc,?_⟩
  rintro ⟨iG⟩
  obtain ⟨T,dT,hT,maxT,⟨iT⟩⟩ := attain
  let : DecidableRel T.Adj := dT
  have eqK := randomTarget_graphIso T G hT hc (iT.symm.trans iG) x x
  intro H dH hH
  exact (maxT H dH hH).trans_eq eqK

#print axioms eventual_exact_barbell_iff
#print axioms eventual_exact_barbell_maximizer
#print axioms eventual_exact_barbell_unique
end
end KiwiLean.S0007
