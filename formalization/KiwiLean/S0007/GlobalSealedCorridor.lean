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
