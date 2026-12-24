import KiwiLean.S0007.BridgeInsertion

/-! Composition in the electrical proofs uses conductance networks. If the
pieces are ordinary simple graphs, the constructed competitors really are
ordinary simple graphs, with identical conductances and random walk. -/
noncomputable section
namespace KiwiLean.S0007.Electrical
variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U]

def SimpleUnit (N : Network V) : Prop :=
  (∀ i, N.c i i=0) ∧ ∀ i j, N.c i j=0 ∨ N.c i j=1

lemma simpleUnit_ofGraph (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    SimpleUnit (ofGraph G hG) := by
  constructor
  · intro i; simp [ofGraph]
  · intro i j
    by_cases h : G.Adj i j <;> simp [ofGraph,h]

lemma simpleUnit_join (A : Network V) (B : Network W) (p : V) (q : W)
    (hA : SimpleUnit A) (hB : SimpleUnit B) : SimpleUnit (unitJoin A B p q) := by
  constructor
  · rintro (i|i)
    · exact hA.1 i
    · exact hB.1 i
  · rintro (i|i) (j|j)
    · exact hA.2 i j
    · change (if i=p ∧ j=q then (1:ℝ) else 0)=0 ∨ (if i=p ∧ j=q then (1:ℝ) else 0)=1
      split <;> simp
    · change (if i=q ∧ j=p then (1:ℝ) else 0)=0 ∨ (if i=q ∧ j=p then (1:ℝ) else 0)=1
      split <;> simp
    · exact hB.2 i j

/-- An irreducible loop-free 0/1 conductance matrix has a connected
simple-graph realization with exactly the same network (not just isomorphic
walk behavior). -/
theorem simpleUnit_realization (N : Network V) [Nonempty V] (h : SimpleUnit N) :
    ∃ (G : SimpleGraph V) (dG : DecidableRel G.Adj) (hG : G.Connected),
      @ofGraph V _ _ G dG hG=N := by
  classical
  let G : SimpleGraph V := {
    Adj := fun i j ↦ 0<N.c i j
    symm := ⟨fun i j hij ↦ by rwa [N.symm j i]⟩
    loopless := ⟨fun i ↦ by rw [h.1]; exact lt_irrefl _⟩ }
  let dG : DecidableRel G.Adj := Classical.decRel _
  have hG : G.Connected := ⟨fun i j ↦ (G.reachable_iff_reflTransGen i j).mpr
    (KiwiLean.S0001.Cut.cutIrreducible_path N.c N.connected i j)⟩
  refine ⟨G,dG,hG,?_⟩
  have hc : (@ofGraph V _ _ G dG hG).c=N.c := by
    funext i j
    change (if G.Adj i j then (1:ℝ) else 0)=_
    by_cases e : G.Adj i j
    · have hp : 0<N.c i j := e
      rcases h.2 i j with hz|ho
      · linarith
      · simp [e,ho]
    · have hp : ¬0<N.c i j := e
      have hz := le_antisymm (le_of_not_gt hp) (N.nonneg _ _)
      simp [e,hz]
  have ext' {A B : Network V} (hC : A.c=B.c) : A=B := by cases A; cases B; congr
  exact ext' hc

theorem inserted_simple_realization (A : Network V) (B : Network W) (P : Network U)
    (p : V) (q : W) (u v : U) (hA : SimpleUnit A) (hB : SimpleUnit B) (hP : SimpleUnit P) :
    ∃ (G : SimpleGraph ((V⊕U)⊕W)) (dG : DecidableRel G.Adj) (hG : G.Connected),
      @ofGraph _ _ _ G dG hG=insertMiddle A B P p q u v := by
  let : Nonempty ((V⊕U)⊕W) := ⟨.inr q⟩
  apply simpleUnit_realization
  exact simpleUnit_join _ B (.inr v) q (simpleUnit_join _ _ p u hA hP) hB

#print axioms inserted_simple_realization
end KiwiLean.S0007.Electrical
