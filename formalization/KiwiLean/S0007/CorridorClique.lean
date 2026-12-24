import KiwiLean.S0007.LayerBridges
import KiwiLean.S0007.ShortEdges
import KiwiLean.S0007.NetworkBounds
import KiwiLean.S0007.ShapeComparisons

/-! No potential or resistance hypotheses are needed to force short-edge
completion at the ends of a stable shortest corridor. The only quantitative
criterion compares a vertex counting statistic, the actual cut mass and K.
-/
namespace KiwiLean.S0007.Electrical
noncomputable section
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma resistance_triangle (N : Network V) (x y z : V) :
    resistance N x z ≤ resistance N x y+resistance N y z := by
  have h₁ := (abs_le.mp (abs_transfer_le N x y x z)).2
  have h₂ := (abs_le.mp (abs_transfer_le N y z x z)).2
  rw [← reciprocity N x z x y] at h₁
  rw [← reciprocity N x z y z] at h₂
  rw [voltage_ground] at h₂
  change voltage N x z x≤_
  linarith only [h₁,h₂]

private lemma partial_fromPoint (N : Network V) (B : Finset V) {b : ℝ} (z : V)
    (hb : ∀ t∈B,b≤resistance N z t) :
    b*massOn (degreeMass N) B ≤ fromPoint (degreeMass N) (resistance N) z := by
  unfold massOn weightMass fromPoint
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : t∈B
  · simp only [onSet,ite_eq_left ht]
    simpa only [mul_comm b] using mul_le_mul_of_nonneg_left (hb t ht) (degreeMass_nonneg N t)
  · simp [onSet,ht,mul_nonneg (degreeMass_nonneg N t) (resistance_nonneg N z t)]

/-- A shortest corridor with r outsiders forces every vertex within distance
d of its first cluster to have the displayed full resistance-weighted
moment. This is the strict switching gain used to complete its near-clique. -/
theorem point_moment_of_corridor (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (A B E : Finset V) {a b s z : V} (w : G.Walk a b)
    (ha : a∈A) (hb : b∈B) (hs : s∈A)
    (hmin : ∀ i∈A, ∀ j∈B,w.length≤G.dist i j)
    (hcover : ∀ v, v∈A ∨ v∈B ∨ v∈E ∨ ∃ i≤w.length,v=w.getVert i) :
    (((w.length-2-2*E.card:ℕ):ℝ)-G.dist s z)*massOn (degreeMass (ofGraph G hG)) B ≤
      fromPoint (degreeMass (ofGraph G hG)) (resistance (ofGraph G hG)) z := by
  apply partial_fromPoint
  intro t ht
  have h := resistance_of_shortest_cluster_corridor G hG A B E a b s t w ha hb hs ht hmin hcover
  have tri := resistance_triangle (ofGraph G hG) s z t
  have d := resistance_le_graph_distance G hG s z
  linarith only [tri,h,d]

/-- At a graph maximal even only with respect to single edge insertions,
a pair near the same corridor end whose common-neighbor count clears the
displayed threshold is adjacent. -/
theorem force_corridor_edge [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (A B E C : Finset V) {a b s t x y : V} (w : G.Walk a b)
    (ha : a∈A) (hb : b∈B) (hs : s∈A) (ht : t∈A)
    (hmin : ∀ i∈A, ∀ j∈B,w.length≤G.dist i j)
    (hcover : ∀ v, v∈A ∨ v∈B ∨ v∈E ∨ ∃ i≤w.length,v=w.getVert i)
    (i : V) (hmax : randomTarget (ofGraph (G ⊔ SimpleGraph.edge x y)
      (hG.mono le_sup_left)) i≤randomTarget (ofGraph G hG) i)
    (hxy : x≠y) (hne : C.Nonempty) (hx : ∀ j∈C,G.Adj x j) (hy : ∀ j∈C,G.Adj y j)
    (hnum : let N := ofGraph G hG
      let g : ℝ := ((w.length-2-2*E.card:ℕ):ℝ)
      2*(volume N+2)^2 < (C.card:ℝ)^2*
        ((2*g-G.dist s x-G.dist t y)*massOn (degreeMass N) B-2*randomTarget N i)) :
    G.Adj x y := by
  by_contra hn
  apply (not_lt_of_ge hmax)
  apply profitable_common_neighbors G hG x y hxy hn C hne hx hy i
  have px := point_moment_of_corridor G hG A B E (z:=x) w ha hb hs hmin hcover
  have py := point_moment_of_corridor G hG A B E (z:=y) w ha hb ht hmin hcover
  have hr := resistance_nonneg (ofGraph G hG) x y
  apply lt_of_lt_of_le hnum
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith only [px,py,hr]

#print axioms force_corridor_edge
end
end KiwiLean.S0007.Electrical
