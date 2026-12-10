module

public import KiwiLean.Wave32_3Lower
public import KiwiLean.Wave32_3Local
public import KiwiLean.Wave32_3Private
public import KiwiLean.Wave32_3Metric

public section
namespace KiwiLean.Wave32_3

/-- The sharp lower bound for every resolving family of triples. -/
theorem resolving_landmark_bound {α : Type*} [Fintype α] [DecidableEq α]
    {L : Finset (Finset α)} (hn : 6 ≤ Fintype.card α) (ht : TripleFamily L) (h : Resolves L) :
    8*(Fintype.card α-1) ≤ 13*L.card := by
  apply counting_lower_bound L ht
  exact {
    support_injective := support_injective_of_resolves h hn
    internal_le_one := internal_le_one_of_resolves h hn
    no_zero_of_internal := no_zero_of_internal_of_resolves h hn
    private_neighbor_unique := fun _ _ hb _ ha _ hc e f =>
      private_neighbor_of_resolves h hn hb ha hc e f
    outer_neighbor_unique := fun _ _ hb _ hu _ hv hbu hbv e f =>
      outer_neighbor_of_resolves h hn hb hu hv hbu hbv e f
    exceptional_disjoint := exceptional_disjoint_of_resolves h hn }

/-- The ceiling of 8(n−1)/13 is a lower bound on the graph metric dimension. -/
theorem johnson_triples_lower (n : ℕ) (hn : 6 ≤ n) :
    (8*(n-1)+12)/13 ≤ metricDimension n := by
  obtain ⟨L,hr,hc⟩ := metricDimension_attained n
  obtain ⟨ht,h⟩ := distanceFamily_iff.mp hr
  have b := resolving_landmark_bound (by simpa using hn) ht h
  rw [Fintype.card_fin,hc] at b
  omega

#print axioms johnson_triples_lower
end KiwiLean.Wave32_3
