import KiwiLean.R404.RingRoughRailRoot

/-! Finite joint masses are recovered from the coupled event reads.
A single countable list of leaf bits works simultaneously for the
entire angular family. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
theorem prices_of_reads {S : Set Signal}
    (ms : ∀ E ∈ S, ∀ n, MeasurableSet (E n)) {G : ℕ → ℝ → Config}
    (law : ∀ n, MeasurePreserving (G n) uniform (siteLaw critical))
    (ok : ∀ E ∈ S, Reads G E) : PositivePrices S := by
  intro F sub
  have mc (n) : MeasurableSet (common F n) := by
    rw [show common F n = ⋂ E ∈ F, E n by ext; simp [common]]
    exact MeasurableSet.biInter F.countable_toSet (fun E h => ms E (sub E h) n)
  have read : eventCauchy uniform (fun n => G n ⁻¹' common F n) := by
    have test := event_cauchy_all uniform (fun i : F => fun n => G n ⁻¹' i.val n)
      (fun i => ok i.val (sub _ i.property))
    apply eventCauchy_congr _ test
    refine Eventually.of_forall fun n => ?_
    ext
    simp [common]
  obtain ⟨v,pay⟩ := eventCauchy_has_mass uniform read
  exact ⟨v,pay.congr fun n => (law n).measureReal_preimage (mc n).nullMeasurableSet⟩

theorem leaf_list {S : Set Signal} (ct : S.Countable)
    (ms : ∀ E ∈ S, ∀ n, MeasurableSet (E n))
    (acy : ∀ E ∈ S, Accessible E) :
    ∃ T : Set Signal, T.Countable ∧ (∀ D ∈ T, Leaf D) ∧ (PositivePrices T → PositivePrices S) := by
  let : Countable S := ct.to_subtype
  choose L small leaf pass using fun i : S => acy i.val i.property
  let T := ⋃ i, L i
  have tiny : T.Countable := countable_iUnion small
  have valid (D) (h : D ∈ T) : Leaf D := by
    obtain ⟨i,mem⟩ := mem_iUnion.mp h
    exact leaf i D mem
  refine ⟨T,tiny,valid,?_⟩
  intro prices
  obtain ⟨G,law,ok⟩ := sample_prices prices tiny (fun D h => (valid D h).measurable)
  apply prices_of_reads ms law
  intro E h
  exact pass ⟨E,h⟩ G law (fun D d => ok D (mem_iUnion.mpr ⟨_,d⟩))

end Banks
open Banks

theorem countable_leaf_prices (charts : DomainCharts) :
    ∃ T : Set Signal, T.Countable ∧ (∀ D ∈ T, Leaf D) ∧ (PositivePrices T → SeparatedPrices) := by
  let M : PortalCutoff := fun _ _ _ _ => 1
  obtain ⟨T,ct,valid,pass⟩ := leaf_list (required_countable M)
    (fun _ h => required_measurable h) (fun _ h => required_accessible charts h)
  exact ⟨T,ct,valid,fun h => ⟨M,pass h⟩⟩

#print axioms countable_leaf_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
