import KiwiLean.R549.RigidityConcreteEquality

/-!
# R549: component isomorphisms are the exact graph certificate

The graph bridge already turns a balanced neighborhood block into a
literal induced-component isomorphism. Conversely, in such components
triangles are impossible and each three-edge path has adjacent
endpoints, so neither local strictness witness can occur.
-/

set_option autoImplicit false

namespace KiwiLean.R549

private lemma completeBlock_noTriangle {d : ℕ} {a b c : Fin d ⊕ Fin d}
    (ab : (completeBipartiteGraph (Fin d) (Fin d)).Adj a b)
    (ac : (completeBipartiteGraph (Fin d) (Fin d)).Adj a c) :
    ¬ (completeBipartiteGraph (Fin d) (Fin d)).Adj b c := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    simp [completeBipartiteGraph_adj] at *

private lemma completeBlock_adj_of_threeEdgePath {d : ℕ} {a b c e : Fin d ⊕ Fin d}
    (ab : (completeBipartiteGraph (Fin d) (Fin d)).Adj a b)
    (bc : (completeBipartiteGraph (Fin d) (Fin d)).Adj b c)
    (ce : (completeBipartiteGraph (Fin d) (Fin d)).Adj c e) :
    (completeBipartiteGraph (Fin d) (Fin d)).Adj a e := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    rcases e with e | e <;> simp [completeBipartiteGraph_adj] at *

variable {V : Type*} (G : SimpleGraph V)

omit G in
private lemma mapComponentEdge {G : SimpleGraph V} {d : ℕ} {v : V}
    (e : G.induce {w | G.Reachable v w} ≃g completeBipartiteGraph (Fin d) (Fin d))
    {a b : {w // G.Reachable v w}} (ab : G.Adj a.val b.val) :
    (completeBipartiteGraph (Fin d) (Fin d)).Adj (e a) (e b) :=
  e.toHom.map_adj ab

/-- Literal component isomorphisms forbid both strictness witnesses. The
converse in the regular positive degree setting is the main graph bridge. -/
theorem noWitnesses_of_componentIsos {d : ℕ}
    (components : ∀ v, Nonempty (G.induce {w | G.Reachable v w} ≃g
      completeBipartiteGraph (Fin d) (Fin d))) :
    ¬ TriangleWitness G ∧ ¬ NeighborhoodPairWitness G := by
  have triangleFree : ¬ TriangleWitness G := by
    rintro ⟨v, a, b, va, vb, ab⟩
    obtain ⟨e⟩ := components v
    let vC : {w // G.Reachable v w} := ⟨v, SimpleGraph.Reachable.refl v⟩
    let aC : {w // G.Reachable v w} := ⟨a, va.reachable⟩
    let bC : {w // G.Reachable v w} := ⟨b, vb.reachable⟩
    exact completeBlock_noTriangle (mapComponentEdge e (a := vC) (b := aC) va)
      (mapComponentEdge e (a := vC) (b := bC) vb)
      (mapComponentEdge e (a := aC) (b := bC) ab)
  have shortPath (v a b w : V) (va : G.Adj v a) (ab : G.Adj a b) (bw : G.Adj b w) :
      G.Adj v w := by
    obtain ⟨e⟩ := components v
    let vC : {x // G.Reachable v x} := ⟨v, SimpleGraph.Reachable.refl v⟩
    let aC : {x // G.Reachable v x} := ⟨a, va.reachable⟩
    let bC : {x // G.Reachable v x} := ⟨b, va.reachable.trans ab.reachable⟩
    let wC : {x // G.Reachable v x} := ⟨w, bC.property.trans bw.reachable⟩
    have inTarget := completeBlock_adj_of_threeEdgePath
      (mapComponentEdge e (a := vC) (b := aC) va)
      (mapComponentEdge e (a := aC) (b := bC) ab)
      (mapComponentEdge e (a := bC) (b := wC) bw)
    exact e.map_adj_iff.mp inTarget
  refine ⟨triangleFree, ?_⟩
  rintro ⟨u, v, a, b, _, uv, aNear, bNear, ab⟩
  rcases aNear with ua | va <;> rcases bNear with ub | vb
  · exact triangleFree ⟨u, a, b, ua, ub, ab⟩
  · exact uv (shortPath u a b v ua ab vb.symm)
  · exact uv (shortPath u b a v ub ab.symm va.symm)
  · exact triangleFree ⟨v, a, b, va, vb, ab⟩

variable [Fintype V] [DecidableRel G.Adj]

/-- At positive regular degree the closed-block certificate is equivalent
to saying every induced connected component is isomorphic to `K_{d,d}`. -/
theorem balancedBlocks_iff_componentIsos {d : ℕ}
    (dPositive : 0 < d) (regular : G.IsRegularOfDegree d) :
    BalancedBipartiteBlocks G d ↔
      ∀ v, Nonempty (G.induce {w | G.Reachable v w} ≃g completeBipartiteGraph (Fin d) (Fin d)) := by
  constructor
  · exact everyComponentIso_of_balancedBlocks dPositive
  · intro components
    obtain ⟨noTriangle, noPair⟩ := noWitnesses_of_componentIsos G components
    exact balancedBlocks_of_noWitnesses dPositive regular noTriangle noPair


open scoped Polynomial

variable [DecidableEq V]

/-- At each degree in the original range, equality is exactly one of the
three cases, with the last case stated using actual graph isomorphisms.
Only the three remaining strict statements are passed in. -/
theorem independentSetCount_eq_reference_iff_componentIsos_of_strictInputs {d t : ℕ}
    (dPositive : 0 < d) (divisible : 2 * d ∣ Fintype.card V) (regular : G.IsRegularOfDegree d)
    (strict : ConcreteRigidityStrictInputs G d) (within : t ≤ Fintype.card V / 2) :
    (independentSetCount G t : ℚ) = balancedReferenceCoeff (Fintype.card V) d t ↔
      t ≤ 2 ∨ (t = 3 ∧ ¬ TriangleWitness G) ∨
      (4 ≤ t ∧ ∀ v, Nonempty (G.induce {w | G.Reachable v w} ≃g
        completeBipartiteGraph (Fin d) (Fin d))) := by
  rw [← balancedBlocks_iff_componentIsos G dPositive regular]
  exact independentSetCount_eq_reference_iff_of_strictInputs G dPositive divisible regular strict within

#print axioms balancedBlocks_iff_componentIsos
#print axioms independentSetCount_eq_reference_iff_componentIsos_of_strictInputs

end KiwiLean.R549
