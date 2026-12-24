import KiwiLean.S0007.ActualBestCutCells
import KiwiLean.S0007.BalancedComparator

/-! Concrete two-cell stability for a genuine global maximizer on an
arbitrary finite vertex type, not only for a supplied near-maximizer.
The comparison graph is explicitly realized on the same vertex type. -/
namespace KiwiLean.S0007
noncomputable section
open Electrical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- Maximization ranges over all connected simple graphs on this vertex set.
The choice of starting vertex is immaterial by the connected-graph
random-target identity. -/
def IsGlobalKemenyMaximizer (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) : Prop :=
  ∀ (T : SimpleGraph V) (dT : DecidableRel T.Adj) (hT : T.Connected),
    randomTarget (@ofGraph _ _ _ T dT hT) x≤randomTarget (ofGraph G hc) x

/-- The balanced comparator, relabeled onto the original vertex set, is an
admissible competitor with the required finite-cubic lower bound. -/
theorem true_maximizer_comparison_lower (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (hn : 18≤Fintype.card V)
    (hm : IsGlobalKemenyMaximizer G hc x) :
    (Fintype.card V:ℝ)^3/54-(Fintype.card V:ℝ)^2/3≤randomTarget (ofGraph G hc) x := by
  classical
  let n := Fintype.card V
  have hn' : 1<n := by dsimp [n]; omega
  let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn')
  let e : V ≃ Fin n := Fintype.equivFin V
  obtain ⟨H,dH,hH,lower⟩ := same_order_balanced_comparator n hn
  let : DecidableRel H.Adj := dH
  let T := H.comap e
  let dT : DecidableRel T.Adj := Classical.decRel _
  let : DecidableRel T.Adj := dT
  let iso : T ≃g H := SimpleGraph.Iso.comap e H
  have ht := iso.connected_iff.mpr hH
  calc _ ≤ randomTarget (@ofGraph _ _ _ H dH hH) (e x) := lower (e x)
       _ = randomTarget (@ofGraph _ _ _ T dT ht) x := (randomTarget_graphIso T H ht hH iso x (e x)).symm
       _ ≤ _ := hm T dT ht

/-- A literal global maximizer above the explicit cutoff has two actual
opposite, large and nearly complete heavy cells on the very same certified
winning edge. The threshold is chosen canonically; no lower comparison,
abstract weights, cut partition, or stability premise is supplied. -/
theorem global_maximizer_has_two_dense_cells (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (hn : 10^40≤Fintype.card V)
    (hm : IsGlobalKemenyMaximizer G hc x) :
    NearmaxCutCertificate G hc x (Real.sqrt (Real.sqrt (Fintype.card V))) ⌈Real.sqrt (Fintype.card V:ℝ)⌉₊ :=
  actual_nearmax_best_cut_cells G hc x (by exact_mod_cast hn)
    (true_maximizer_comparison_lower G hc x (by omega) hm)

#print axioms true_maximizer_comparison_lower
#print axioms global_maximizer_has_two_dense_cells
end
end KiwiLean.S0007
