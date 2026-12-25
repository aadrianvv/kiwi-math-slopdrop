import KiwiLean.R404.RingRoughSignalPortals

/-! No coupling is part of the angular price hypothesis. All prices
are ordinary unconditioned probabilities of requiring finitely many
axial two-terminal paths in one critical sample. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

def atlasSignals (R : ℕ → ℝ) : Set Signal :=
  ⋃ n : ℕ, ⋃ i : ℕ, ⋃ _ : atlasClean n i, ⋃ T : Palette n,
    range fun j => fun k => atlasSignal i T j (R k)

def AngularPathPrices : Prop :=
  ∀ R : ℕ → ℝ, (∀ k, 0 < R k) → Tendsto R atTop atTop → ∃ L : PortalCutoff,
    PositivePrices (portalSignals R (fun _ => 0) L ∪ atlasSignals R)

theorem angular_from_prices (prices : AngularPathPrices) : FlatAngularReads uniform := by
  intro R rp inf
  obtain ⟨L,price⟩ := prices R rp inf
  have ct : (atlasSignals R).Countable := by
    unfold atlasSignals
    repeat' refine countable_iUnion (fun _ => ?_)
    exact countable_range _
  have ms : ∀ E ∈ portalSignals R (fun _ => 0) L ∪ atlasSignals R, ∀ k, MeasurableSet (E k) := by
    rintro E (h|h)
    · exact shifted_portal_measurable _ _ _ E h
    simp only [atlasSignals,mem_iUnion,mem_range] at h
    obtain ⟨n,i,_,T,j,rfl⟩ := h
    exact fun _ => atlas_signal_measurable ..
  obtain ⟨G,law,read⟩ := sample_prices price ((portal_countable ..).union ct) ms
  refine ⟨G,law,sample_portals (L:=L) (fun E h => read E (.inl h)),?_⟩
  intro n i clear T j
  refine read (fun k => atlasSignal i T j (R k)) (.inr ?_)
  simp only [atlasSignals,mem_iUnion,mem_range]
  exact ⟨n,i,clear,T,j,rfl⟩

theorem sharp_of_path_prices (charts : DomainCharts) (prices : AngularPathPrices) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c :=
  sharp_of_axial_paths charts (angular_from_prices prices)

#print axioms angular_from_prices
#print axioms sharp_of_path_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
