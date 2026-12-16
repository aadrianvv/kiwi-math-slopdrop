import KiwiLean.R412.SplitTree

/-!
# R412 §6: a finite optimal star location

The maximizing pair determines a unique distance vector. The winning
term in the two-leaf formula changes on at least one tree edge. Such an
edge separates the leaves, and the distance vector puts the point on
that edge. This also handles a tie at a junction or a zero internal edge.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412

variable {V E J : Type*}

/-- The terminal extensions force every diagonal leaf pair to be
strictly worse. M bounds the absolute root-path scores, I bounds the
length common to two distinct root paths, and T is the terminal length. -/
theorem diagonal_inferior (D : PseudoMetricSpace V) (leaf : J → V) (o : V) (score : J → ℝ)
    {T M I : ℝ} (hT : I + 4*M < T) (hs : ∀ i, |score i| ≤ M)
    (hterminal : ∀ i, T ≤ pdist D o (leaf i))
    (hpair : ∃ j k, pdist D o (leaf j) + pdist D o (leaf k) - pdist D (leaf j) (leaf k) ≤ 2*I) :
    let r := fun i => pdist D o (leaf i) - 2*score i
    ∀ i, ∃ j k, pairScore D leaf r i i < pairScore D leaf r j k := by
  intro r i
  obtain ⟨j,k,hjk⟩ := hpair
  refine ⟨j,k,?_⟩
  unfold pairScore r
  rw [pdist_zero]
  linarith [(abs_le.mp (hs i)).2,(abs_le.mp (hs j)).1,(abs_le.mp (hs k)).1,hterminal i]

namespace SplitTree

variable (T : SplitTree V E) [Fintype E] {leaf : J → V} {r : J → ℝ}
  {p : V → ℝ} {a b : J} {s : ℝ} {e : E}

/-- Distances from position t on edge e, measured from its u-end. -/
def onEdge (e : E) (t : ℝ) (x : V) :=
  if T.side e x then T.cost e - t + pdist T.metric (T.v e) x
  else t + pdist T.metric (T.u e) x

theorem on_edge_of_sum (hp : DistanceVector T.metric p)
    (he : p (T.u e) + p (T.v e) = T.cost e) :
    p = T.onEdge e (p (T.u e)) := by
  funext x
  have ha := hp.upper x (T.u e)
  have hb := hp.upper x (T.v e)
  rw [pdist_sym] at ha hb
  have h₁ := hp.lower (T.u e) x
  have h₂ := hp.lower (T.v e) x
  have hh := T.across e x
  unfold onEdge
  cases hs : T.side e x <;> simp only [hs,Bool.false_eq_true,ite_true,ite_false] at hh ⊢ <;>
    linarith

/-- A maximizing pair with strictly inferior diagonals is realized on
some edge separating its two leaves. -/
theorem find_edge (h : Balanced T.metric leaf r a b s p)
    (hself : ∀ i, ∃ j k, pairScore T.metric leaf r i i < pairScore T.metric leaf r j k) :
    ∃ e, T.side e (leaf a) ≠ T.side e (leaf b) ∧ p (T.u e) + p (T.v e) = T.cost e := by
  let F (z : V) := pdist T.metric z (leaf a) - r a - s
  let G (z : V) := pdist T.metric z (leaf b) - r b - s
  let P (z : V) := F z ≤ G z
  have positive (i : J) : 0 < r i + s := by
    obtain ⟨j,k,hjk⟩ := hself i
    have hh := hjk.trans_le (h.maximal j k)
    unfold pairScore at hh
    rw [pdist_zero] at hh
    linarith
  have hdist : pdist T.metric (leaf a) (leaf b) = r a + s + (r b + s) := by
    rw [← h.on_segment,h.at_left,h.at_right]
  have ha : P (leaf a) := by
    unfold P F G
    rw [pdist_zero,hdist]
    linarith [positive a]
  have hb : ¬ P (leaf b) := by
    unfold P F G
    rw [pdist_zero,pdist_sym,hdist]
    linarith [positive b]
  obtain ⟨e,he⟩ := T.connected P (leaf a) (leaf b) ha hb
  have hsep : T.side e (leaf a) ≠ T.side e (leaf b) := by
    intro hh
    apply he
    unfold P F G
    rw [T.across,T.across e (leaf b),hh]
    exact propext ⟨fun _ => by linarith,fun _ => by linarith⟩
  have hbetween := T.between hsep
  have hlen := T.edge_length e
  have hl := h.vector.lower (T.u e) (T.v e)
  have ht (z : V) : pdist T.metric (T.v e) z ≤ T.cost e + pdist T.metric (T.u e) z := by
    rw [← hlen,pdist_sym _ (T.u e) (T.v e)]
    exact pdist_tri _ _ _ _
  refine ⟨e,hsep,le_antisymm ?_ (hlen.symm.trans_le hl)⟩
  have hp (z : V) : p z = max (F z) (G z) := h.formula z
  by_cases hu : P (T.u e)
  · have hv : ¬ P (T.v e) := fun hv => he (propext (iff_of_true hu hv))
    rw [hp,hp (T.v e),max_eq_right hu,max_eq_left (le_of_not_ge hv)]
    unfold F G
    linarith [ht (leaf a)]
  · have hv : P (T.v e) := by
      by_contra hv
      exact he (propext (iff_of_false hu hv))
    rw [hp,hp (T.v e),max_eq_left (le_of_not_ge hu),max_eq_right hv]
    unfold F G
    linarith [ht (leaf b)]

/-- Reconstruction (T9), including existence of an actual edge
coordinate and minimax optimality against all distance vectors. -/
theorem reconstruct [Fintype J] [Nonempty J] (leaf : J → V) (r : J → ℝ)
    (hself : ∀ i, ∃ j k, pairScore T.metric leaf r i i < pairScore T.metric leaf r j k) :
    ∃ (a b : J) (e : E) (t s : ℝ), a ≠ b ∧ T.side e (leaf a) ≠ T.side e (leaf b) ∧
      0 ≤ t ∧ t ≤ T.cost e ∧ Balanced T.metric leaf r a b s (T.onEdge e t) ∧
      ∀ q : V → ℝ, DistanceVector T.metric q → ∀ d, (∀ i, q (leaf i) - r i ≤ d) → s ≤ d := by
  obtain ⟨a,b,s,p,h⟩ := exists_balance T.four_point leaf r
  obtain ⟨e,hsep,he⟩ := T.find_edge h hself
  have hp := T.on_edge_of_sum h.vector he
  refine ⟨a,b,e,p (T.u e),s,h.distinct hself,hsep,h.vector.nonneg _,?_,?_,?_⟩
  · linarith [h.vector.nonneg (T.v e)]
  · rwa [← hp]
  · exact fun _ hq _ hd => h.optimal hq hd

end SplitTree
end KiwiLean.R412
