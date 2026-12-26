import KiwiLean.R404.RingRoughFreeLabel

/-! Each subpanel in general position is admissible, so the
averaged observations supply ordinary limits by slow decrease. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Exact

namespace Query
variable {ι : Type} [Fintype ι] {F : ι → Query}

theorem voting (T : Query)
    (avg : ∃ v, Mean (fun n => mass (T.vote n)) v) : Steady T.vote := by
  obtain ⟨v,pay⟩ := avg
  obtain ⟨D,P,Q,b,h⟩ := T
  have sm := h.slow b
  cases b
  · have eq (n) : 1-mass (event D P Q false n) = mass (link D P Q false n) := by
      change 1-mass (link D P Q false n)ᶜ = _
      rw [link,mass_compl (path_ms ..),sub_sub_cancel]
    have avg : Mean (fun n => mass (link D P Q false n)) (1-v) := by
      change Mean (fun n => mass (event D P Q false n)) v at pay
      simpa only [eq] using pay.complement
    exact (h.steady (sm.limit avg)).neg
  exact h.steady (sm.limit pay)

omit [Fintype ι] in
theorem GenericAverages.good (pay : GenericAverages) (free : Free F) (i : ι) :
    Steady (F i).vote := by
  let f : Unit → ι := fun _ => i
  have inj : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
  apply voting
  have eq : panel (F ∘ f) = (F i).vote := by ext; simp [panel,f]
  simpa only [eq] using pay _ (free.restrict inj)

theorem panel_steady (F : ι → Query) (one : ∀ i, Steady (F i).vote) :
    Steady (panel F) := by
  suffices ∀ S : Finset ι, Steady (fun n => {ω | ∀ i ∈ S, ω ∈ (F i).vote n}) by
    unfold panel
    simpa only [Finset.mem_univ,true_implies] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro ε ep
    refine ⟨0,?_⟩
    intro n _ t _
    simpa [mass,errors] using ep.le
  | @insert i S _ ih =>
    have eq (n) : {ω | ∀ j ∈ insert i S, ω ∈ (F j).vote n} =
        (F i).vote n ∩ {ω | ∀ j ∈ S, ω ∈ (F j).vote n} := by
      ext; simp
    simp only [eq]
    exact (one i).both ih

theorem GenericAverages.limit (pay : GenericAverages) (free : Free F) :
    ∃ v, Tendsto (fun n => mass (panel F n)) atTop (𝓝 v) := by
  obtain ⟨v,h⟩ := pay F free
  exact ⟨v,(panel_steady F (pay.good free)).slow.limit h⟩

#print axioms GenericAverages.limit
end Query

end Banks.Exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
