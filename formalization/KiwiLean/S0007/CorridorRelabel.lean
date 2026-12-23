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
  simp only [e.map_adj_iff]

#print axioms randomTarget_equiv_conductance
#print axioms randomTarget_graphIso
end KiwiLean.S0007.Electrical
