import KiwiLean.R549.EdgeBudgetCoverSaturation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Sharp endpoint upper bound at an arbitrary edge budget

Fix a reference saturated cover. Encode any other one by the connected
components on which it exchanges the two colors. Each marked component
contains at least `d` vertices of the reference cover, which are charged
to disjoint component fibers.
-/

open scoped BigOperators
open Finset

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem membership_toggles_along_edge {S : Finset V}
    (bipartition : G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ)
    {u v : V} (edge : G.Adj u v) : u ∈ S ↔ v ∉ S := by
  rcases bipartition.mem_of_adj edge with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨fun _ => hv, fun _ => hu⟩
  · change u ∉ S at hu
    exact ⟨fun huS => (hu huS).elim, fun hvNot => (hvNot hv).elim⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem agreement_constant_on_component {A B : Finset V}
    (aColor : G.IsBipartiteWith (A : Set V) (A : Set V)ᶜ)
    (bColor : G.IsBipartiteWith (B : Set V) (B : Set V)ᶜ)
    {u v : V} (connected : G.Reachable u v) :
    (u ∈ A ↔ u ∈ B) ↔ (v ∈ A ↔ v ∈ B) := by
  obtain ⟨walk⟩ := connected
  induction walk with
  | nil => rfl
  | cons edge _ ih =>
      have a := membership_toggles_along_edge G aColor edge
      have b := membership_toggles_along_edge G bColor edge
      exact (by tauto : (_ ↔ _) ↔ (_ ↔ _)).trans ih

/-- Components on which the candidate drops a vertex from the reference independent color. -/
private noncomputable def flippedComponents (reference candidate : Finset V) :
    Finset G.ConnectedComponent := by
  classical
  exact (reference \ candidate).image G.connectedComponentMk

/-- Only components with at least d vertices in the reference cover
can be exchanged. Their fibers in the cover are disjoint. -/
private noncomputable def affordableComponents (referenceCover : Finset V) (d : ℕ) :
    Finset G.ConnectedComponent := by
  classical
  exact (referenceCover.image G.connectedComponentMk).filter
    (fun c => d ≤ (referenceCover.filter (fun v => G.connectedComponentMk v = c)).card)

/-- Membership in the flip code is exactly disagreement of the two colors
at any vertex, not merely the existence of an edge there. -/
private theorem mem_flippedComponents_iff_disagreement {reference candidate : Finset V} {d : ℕ}
    (positive : 0 < d)
    (referenceColor : G.IsBipartiteWith (reference : Set V) (reference : Set V)ᶜ)
    (candidateColor : G.IsBipartiteWith (candidate : Set V) (candidate : Set V)ᶜ)
    (referenceDegree : ∀ v ∉ reference, G.degree v = d) (v : V) :
    G.connectedComponentMk v ∈ flippedComponents G reference candidate ↔
      ¬ (v ∈ reference ↔ v ∈ candidate) := by
  classical
  unfold flippedComponents
  constructor
  · intro marked agree
    obtain ⟨u, hu, sameComponent⟩ := Finset.mem_image.1 marked
    obtain ⟨inReference, outsideCandidate⟩ := Finset.mem_sdiff.1 hu
    have same := agreement_constant_on_component G referenceColor candidateColor
      (SimpleGraph.ConnectedComponent.exact sameComponent)
    exact outsideCandidate (same.2 agree |>.1 inReference)
  · intro disagree
    by_cases inReference : v ∈ reference
    · have outsideCandidate : v ∉ candidate :=
        fun inCandidate => disagree (iff_of_true inReference inCandidate)
      exact Finset.mem_image.2 ⟨v, Finset.mem_sdiff.2 ⟨inReference, outsideCandidate⟩, rfl⟩
    · have inCandidate : v ∈ candidate := by
        by_contra outsideCandidate
        exact disagree (iff_of_false inReference outsideCandidate)
      have degreePositive : 0 < G.degree v := by rw [referenceDegree v inReference]; exact positive
      have cardPositive : 0 < (G.neighborFinset v).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact degreePositive
      obtain ⟨u, neighbor⟩ := Finset.card_pos.1 cardPositive
      have adjacent := (G.mem_neighborFinset v u).1 neighbor
      have uReference := (membership_toggles_along_edge G referenceColor (G.adj_symm adjacent)).2
        inReference
      have uOutsideCandidate := (membership_toggles_along_edge G candidateColor adjacent).1 inCandidate
      exact Finset.mem_image.2 ⟨u, Finset.mem_sdiff.2 ⟨uReference, uOutsideCandidate⟩,
        SimpleGraph.ConnectedComponent.sound (G.adj_symm adjacent).reachable⟩

/-- A vertex dropped from the reference color is in the candidate cover.
Its d neighbors all belong to the same component of the reference cover. -/
private theorem flippedComponents_subset_affordable {reference candidate : Finset V} {d : ℕ}
    (positive : 0 < d)
    (referenceColor : G.IsBipartiteWith (reference : Set V) (reference : Set V)ᶜ)
    (candidateDegree : ∀ v ∉ candidate, G.degree v = d) :
    flippedComponents G reference candidate ⊆ affordableComponents G (univ \ reference) d := by
  classical
  intro c hc
  obtain ⟨v, dropped, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨vReference, vNotCandidate⟩ := Finset.mem_sdiff.1 dropped
  let C := (univ \ reference : Finset V)
  let fiber := C.filter (fun w => G.connectedComponentMk w = G.connectedComponentMk v)
  have neighborhood : G.neighborFinset v ⊆ fiber := by
    intro w hw
    have adjacent := (G.mem_neighborFinset v w).1 hw
    have notReference := (membership_toggles_along_edge G referenceColor adjacent).1 vReference
    exact Finset.mem_filter.2
      ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, notReference⟩,
        SimpleGraph.ConnectedComponent.sound (G.adj_symm adjacent).reachable⟩
  have expensive : d ≤ fiber.card := by
    rw [← candidateDegree v vNotCandidate, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card neighborhood
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (positive.trans_le expensive)
  obtain ⟨inCover, sameComponent⟩ := Finset.mem_filter.1 hw
  exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨w, inCover, sameComponent⟩, expensive⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem affordable_component_card_bound (C : Finset V) {d : ℕ} (positive : 0 < d) :
    (affordableComponents G C d).card ≤ C.card / d := by
  classical
  let allComponents := C.image G.connectedComponentMk
  let affordable := affordableComponents G C d
  let fiber := fun c => (C.filter (fun v => G.connectedComponentMk v = c)).card
  have subset : affordable ⊆ allComponents := Finset.filter_subset _ _
  have costs : ∀ c ∈ affordable, d ≤ fiber c := fun _ hc => (Finset.mem_filter.1 hc).2
  have charges : d * affordable.card ≤ C.card := by
    calc
      d * affordable.card = ∑ _c ∈ affordable, d := by simp [Nat.mul_comm]
      _ ≤ ∑ c ∈ affordable, fiber c := Finset.sum_le_sum costs
      _ ≤ ∑ c ∈ allComponents, fiber c :=
        Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _)
      _ = C.card := (Finset.card_eq_sum_card_image G.connectedComponentMk C).symm
  exact (Nat.le_div_iff_mul_le positive).2 (by simpa only [Nat.mul_comm] using charges)

/-- At the saturated endpoint, the number of independent sets of size `n-a`
is at most `2^(a/d)`. This is the upper half of the sharp endpoint statement
in EDGE-BUDGET.md; it does not assume or construct an extremizer. -/
theorem edge_budget_endpoint_upper_bound {d a : ℕ} (budget : EdgeBudgetHypotheses G d a) :
    independentSetCount G (Fintype.card V - a) ≤ 2 ^ (a / d) := by
  classical
  let choices := independentExtensions G ∅ (Fintype.card V - a)
  change choices.card ≤ 2 ^ (a / d)
  by_cases none : choices = ∅
  · simp [none]
  · obtain ⟨reference, href⟩ := Finset.nonempty_iff_ne_empty.2 none
    have refIndependent : G.IsIndepSet (reference : Set V) :=
      ((mem_independentExtensions G).1 href).2.2
    have aLe : a ≤ Fintype.card V := by
      have paid := card_independent_add_budget_le G reference budget refIndependent
      omega
    have shape (S : Finset V) (hS : S ∈ choices) :
        G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ ∧ (∀ v ∉ S, G.degree v = d) := by
      obtain ⟨_, size, independent⟩ := (mem_independentExtensions G).1 hS
      have endpoint := edgeBudget_endpoint_bipartition G S budget independent (by omega)
      exact ⟨endpoint.2.1, endpoint.2.2.1⟩
    obtain ⟨referenceColor, referenceDegree⟩ := shape reference href
    let cover := (univ \ reference : Finset V)
    let affordable := affordableComponents G cover d
    have coverSize : cover.card = a := by
      have refSize := ((mem_independentExtensions G).1 href).2.1
      change (univ \ reference).card = a
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ reference), Finset.card_univ]
      omega
    have maps : Set.MapsTo (flippedComponents G reference) (choices : Set (Finset V))
        (affordable.powerset : Set (Finset G.ConnectedComponent)) := by
      intro candidate h
      have candidateDegree := (shape candidate (Finset.mem_coe.1 h)).2
      exact Finset.mem_coe.2 (Finset.mem_powerset.2
        (flippedComponents_subset_affordable G budget.degreePositive referenceColor candidateDegree))
    have distinguishes : (choices : Set (Finset V)).InjOn (flippedComponents G reference) := by
      intro A hA B hB sameCode
      have aColor := (shape A (Finset.mem_coe.1 hA)).1
      have bColor := (shape B (Finset.mem_coe.1 hB)).1
      ext v
      have sameMark : G.connectedComponentMk v ∈ flippedComponents G reference A ↔
          G.connectedComponentMk v ∈ flippedComponents G reference B := by rw [sameCode]
      rw [mem_flippedComponents_iff_disagreement G budget.degreePositive referenceColor aColor
          referenceDegree,
          mem_flippedComponents_iff_disagreement G budget.degreePositive referenceColor bColor
          referenceDegree] at sameMark
      tauto
    have count := Finset.card_le_card_of_injOn (flippedComponents G reference) maps distinguishes
    have occupancy : affordable.card ≤ a / d := by
      have bound := affordable_component_card_bound G cover budget.degreePositive
      rwa [coverSize] at bound
    rw [Finset.card_powerset] at count
    exact count.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) occupancy)

end KiwiLean.R549
