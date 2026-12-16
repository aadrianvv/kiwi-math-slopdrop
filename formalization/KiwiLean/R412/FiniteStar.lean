import KiwiLean.R412.TerminalExtension

/-!
# R412 §6: reconstruction on a Mathlib finite tree

No abstract cut, leaf coverage, four-point or self-pair hypotheses:
the input is an ordinary finite nontrivial simple tree with an internal
root and nonnegative edge lengths. Both artificial and real terminal
edges are lengthened temporarily; the reconstruction gives a position
on an actual edge minimizing the leaf objective against every admissible
one-point metric extension.
-/

set_option autoImplicit false
open SimpleGraph Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.TreeCuts

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

def extended (G : SimpleGraph V) [G.LocallyFinite] (w : G.edgeSet → ℝ) (U : ℝ)
    (e : G.edgeSet) :=
  if ∃ v ∈ e.val, G.degree v = 1 then U else w e

variable [Fintype V] [Fintype G.edgeSet] [Nontrivial V]

theorem finite_star (hG : G.IsTree) (o : V) (ho : G.degree o ≠ 1)
    (w : G.edgeSet → ℝ) (hw : ∀ e, 0 ≤ w e) {M U : ℝ} (hM : 0 ≤ M)
    (hU : 4*((Fintype.card G.edgeSet:ℝ)*M) < U) :
    let leaf := fun x : Leaves G => x.val
    ∃ T : SplitTree V G.edgeSet, T.cost = extended G w U ∧ T.side = cut G o ∧
      (∀ e, T.side e o = false) ∧ (∀ e, s(T.u e,T.v e) = e.val) ∧ T.spans leaf ∧
      (∀ (x y : V) (p : G.Walk x y), pdist T.metric x y ≤ walkCost T.cost p ∧
        (p.IsTrail → pdist T.metric x y = walkCost T.cost p)) ∧
      ∀ z : G.edgeSet → ℝ, (∀ e, |z e| ≤ M) →
        let r := T.radii o leaf z
        ∃ (a b : Leaves G) (e : G.edgeSet) (t s : ℝ),
          a ≠ b ∧ T.side e (leaf a) ≠ T.side e (leaf b) ∧ 0 ≤ t ∧ t ≤ T.cost e ∧
          Balanced T.metric leaf r a b s (T.onEdge e t) ∧
          ∀ q : V → ℝ, DistanceVector T.metric q → ∀ d, (∀ i, q (leaf i) - r i ≤ d) → s ≤ d := by
  intro leaf
  have hn : ∀ e, 0 ≤ extended G w U e := by
    intro e
    unfold extended
    split
    · exact le_trans (by positivity) hU.le
    · exact hw _
  obtain ⟨T,ht,hs,hr,hid,hl,hp⟩ := weighted_tree hG o (extended G w U) hn
  have he (e : G.edgeSet) (h : G.degree (T.v e) = 1) : U ≤ T.cost e := by
    rw [ht,extended]
    have hm : T.v e ∈ e.val := by rw [← hid]; simp
    rw [ite_eq_left (show ∃ v ∈ e.val, G.degree v = 1 from ⟨_,hm,h⟩)]
  refine ⟨T,ht,hs,hr,hid,hl,?_,?_⟩
  · intro x y p
    rw [ht]
    exact ⟨(hp x y).1 p,(hp x y).2 p⟩
  intro z hz
  obtain ⟨x,_,_,hx,_⟩ := hG.exists_ne_and_degree_eq_one
  have : Nonempty (Leaves G) := ⟨⟨x,hx⟩⟩
  exact T.reconstruct leaf (T.radii o leaf z) (strict_self T hG hs hid hl ho he hU z hz)

end KiwiLean.R412.TreeCuts
