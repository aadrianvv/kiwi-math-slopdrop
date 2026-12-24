import KiwiLean.R549.RigidityLowDegrees

/-!
# R549: a triangle contributes three singleton-boundary edges

Counting ordered edges inside each open neighborhood gives the six
ordered presentations of each three-clique. This identifies the cubic
correction with the ordinary triangle count and the same aggregate
`6T` appearing in the rigidity companion.
-/

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private def orderedTrianglePresentations : Finset (Σ _ : V, Σ _ : V, V) :=
  univ.sigma fun v =>
    (boundary G {v}).sigma fun a => (boundary G {v}).filter (G.Adj a)

omit [DecidableEq V] in
private lemma mem_orderedTrianglePresentations {v a b : V} :
    ⟨v, ⟨a, b⟩⟩ ∈ orderedTrianglePresentations G ↔ G.Adj v a ∧ G.Adj v b ∧ G.Adj a b := by
  simp [orderedTrianglePresentations, mem_boundary]

omit [DecidableEq V] in
private lemma card_orderedTrianglePresentations :
    (orderedTrianglePresentations G).card = 2 * singletonBoundaryEdgeSum G := by
  simp only [orderedTrianglePresentations, Finset.card_sigma]
  change (∑ v : V, crossCount G (boundary G {v}) (boundary G {v})) = _
  rw [singletonBoundaryEdgeSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => crossCount_self G (boundary G {v})

private def markedThreeCliques : Finset (Σ _ : Finset V, Σ _ : V, V) :=
  (G.cliqueFinset 3).sigma fun T => T.sigma T.erase

private lemma mem_markedThreeCliques {T : Finset V} {v a : V} :
    ⟨T, ⟨v, a⟩⟩ ∈ markedThreeCliques G ↔
      G.IsNClique 3 T ∧ v ∈ T ∧ a ≠ v ∧ a ∈ T := by
  simp [markedThreeCliques, SimpleGraph.mem_cliqueFinset_iff, Finset.mem_erase]

private lemma card_markedThreeCliques : (markedThreeCliques G).card = 6 * (G.cliqueFinset 3).card := by
  simp only [markedThreeCliques, Finset.card_sigma]
  calc
    (∑ T ∈ G.cliqueFinset 3, ∑ v ∈ T, (T.erase v).card) =
        ∑ T ∈ G.cliqueFinset 3, 6 := by
      apply Finset.sum_congr rfl
      intro T hT
      have cardT := (G.isNClique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp hT)).2
      have mark : ∀ v ∈ T, (T.erase v).card = 2 := by
        intro v hv
        rw [Finset.card_erase_of_mem hv, cardT]
      have := Finset.sum_const_nat mark
      rw [cardT] at this
      exact this
    _ = _ := by simp [Nat.mul_comm]

private lemma presentations_card_eq : (orderedTrianglePresentations G).card = (markedThreeCliques G).card := by
  classical
  let forget (x : Σ _ : V, Σ _ : V, V) : Σ _ : Finset V, Σ _ : V, V :=
    ⟨{x.1, x.2.1, x.2.2}, ⟨x.1, x.2.1⟩⟩
  apply Finset.card_bij (fun x _ => forget x)
  · rintro ⟨v, a, b⟩ hx
    obtain ⟨va, vb, ab⟩ := (mem_orderedTrianglePresentations G).mp hx
    exact (mem_markedThreeCliques G).mpr ⟨SimpleGraph.is3Clique_triple_iff.mpr ⟨va, vb, ab⟩,
      by simp, G.ne_of_adj va |>.symm, by simp⟩
  · rintro ⟨v, a, b⟩ h1 ⟨w, c, e⟩ h2 same
    have vw : v = w := congrArg (fun x : Σ _ : Finset V, Σ _ : V, V => x.2.1) same
    have ac : a = c := congrArg (fun x : Σ _ : Finset V, Σ _ : V, V => x.2.2) same
    subst w c
    have sameSet : ({v, a, b} : Finset V) = {v, a, e} :=
      congrArg (fun x : Σ _ : Finset V, Σ _ : V, V => x.1) same
    have bIn : b ∈ ({v, a, e} : Finset V) := by rw [← sameSet]; simp
    obtain ⟨_, vb, ab⟩ := (mem_orderedTrianglePresentations G).mp h1
    have be : b = e := by
      simpa only [Finset.mem_insert, Finset.mem_singleton,
        (G.ne_of_adj vb).symm, (G.ne_of_adj ab).symm, false_or] using bIn
    subst e
    rfl
  · rintro ⟨T, v, a⟩ ht
    obtain ⟨clique, vT, av, aT⟩ := (mem_markedThreeCliques G).mp ht
    have size : T.card = 3 := (G.isNClique_iff.mp clique).2
    have lastSize : ((T.erase v).erase a).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨av, aT⟩),
        Finset.card_erase_of_mem vT, size]
    obtain ⟨b, hb⟩ : ((T.erase v).erase a).Nonempty :=
      Finset.card_pos.mp (by rw [lastSize]; decide)
    obtain ⟨ba, bv, bT⟩ := by simpa only [Finset.mem_erase] using hb
    have va : G.Adj v a := clique.isClique vT aT av.symm
    have vb : G.Adj v b := clique.isClique vT bT bv.symm
    have ab : G.Adj a b := clique.isClique aT bT ba.symm
    have sameSet : ({v, a, b} : Finset V) = T := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      · rw [size]
        exact le_of_eq (G.isNClique_iff.mp (SimpleGraph.is3Clique_triple_iff.mpr ⟨va, vb, ab⟩)).2.symm
    refine ⟨⟨v, ⟨a, b⟩⟩, (mem_orderedTrianglePresentations G).mpr ⟨va, vb, ab⟩, ?_⟩
    change (⟨{v, a, b}, ⟨v, a⟩⟩ : Σ _ : Finset V, Σ _ : V, V) = ⟨T, ⟨v, a⟩⟩
    rw [sameSet]

/-- Every triangle contributes an edge to each of its three vertices'
open neighborhoods, with no double counting within a neighborhood. -/
theorem singletonBoundaryEdgeSum_eq_three_triangles :
    singletonBoundaryEdgeSum G = 3 * (G.cliqueFinset 3).card := by
  have count := presentations_card_eq G
  rw [card_orderedTrianglePresentations, card_markedThreeCliques] at count
  omega

/-- Inclusion-exclusion for the cubic coefficient in the marked-count
coordinates of the main proof. -/
theorem six_independentSetCount_three_with_triangles {d : ℕ} (regular : G.IsRegularOfDegree d) :
    let n := Fintype.card V
    let r : ℤ := (↑(n - d - 1) : ℤ)
    6 * (independentSetCount G 3 : ℤ) + 6 * ((G.cliqueFinset 3).card : ℤ) =
      (n : ℤ) * (r * r - r - (d : ℤ) * ((n : ℤ) - 2 * d)) := by
  have count := six_independentSetCount_three G regular
  rw [singletonBoundaryEdgeSum_eq_three_triangles] at count
  push_cast at count
  convert count using 1
  ring

#print axioms singletonBoundaryEdgeSum_eq_three_triangles
#print axioms six_independentSetCount_three_with_triangles

end KiwiLean.R549
