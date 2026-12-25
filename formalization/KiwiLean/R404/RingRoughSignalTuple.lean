import KiwiLean.R404.RingRoughSignalAngular

/-! A ranked tuple uses a countable collection of sector and strip
tests, and finitely many observations of the guard raster. This
collection is selected separately for each tuple and square width. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

def tupleSignals {S : Finset Index} {k : ℕ} (e γ δ a : ℝ) (T : S → PixelTest)
    (B : Finset Site) (y : Tuple k) (L : Fin k → PortalCutoff) (M : Fin k → ℕ) : Set Signal :=
  (⋃ j, portalSignals meshRadius (fun n => points γ n y j) (L j)) ∪
  (⋃ i, range (rasterSignal γ δ B y (T i))) ∪
  (⋃ j, ⋃ m, ⋃ _ : M j ≤ m, ⋃ idx, range (shellSignal e γ δ a y j m idx))

theorem sample_tuple {S : Finset Index} {k : ℕ} {e γ δ a : ℝ} {T : S → PixelTest}
    {B : Finset Site} {y : Tuple k} {L : Fin k → PortalCutoff} {M : Fin k → ℕ}
    (prices : PositivePrices (tupleSignals e γ δ a T B y L M)) :
    ∃ G : ℕ → ℝ → Config, (∀ n, MeasurePreserving (G n) uniform (siteLaw critical)) ∧
      (∀ j, Rim.PortalReads uniform G meshRadius (fun n => points γ n y j)) ∧
      (∀ i pair, eventCauchy uniform (fun n => G n ⁻¹' rasterSignal γ δ B y (T i) pair n)) ∧
      ∀ j, ∀ᶠ m in atTop, ∀ idx pair,
        eventCauchy uniform (fun n => G n ⁻¹' shellSignal e γ δ a y j m idx pair n) := by
  have ct : (tupleSignals e γ δ a T B y L M).Countable := by
    refine Countable.union (Countable.union (countable_iUnion fun _ => portal_countable ..)
      (countable_iUnion fun _ => countable_range _)) ?_
    repeat' refine countable_iUnion (fun _ => ?_)
    exact countable_range _
  have ms : ∀ E ∈ tupleSignals e γ δ a T B y L M, ∀ n, MeasurableSet (E n) := by
    simp only [tupleSignals,Set.mem_union,mem_iUnion,mem_range]
    rintro E ((⟨j,h⟩|⟨i,p,rfl⟩)|⟨j,m,_,idx,p,rfl⟩) n
    · exact shifted_portal_measurable _ _ _ E h n
    · unfold rasterSignal paintSignal
      exact gated_measurable ..
    unfold shellSignal bareGate
    exact gated_measurable ..
  obtain ⟨G,law,read⟩ := sample_prices prices ct ms
  refine ⟨G,law,?_,?_,?_⟩
  · intro j
    exact sample_portals (L:=L j) (fun E h => read E (.inl (.inl (mem_iUnion.mpr ⟨j,h⟩))))
  · intro i p
    exact read _ (.inl (.inr (mem_iUnion.mpr ⟨i,mem_range_self p⟩)))
  intro j
  filter_upwards [eventually_ge_atTop (M j)] with m big idx p
  refine read _ (.inr ?_)
  simp only [mem_iUnion,mem_range]
  exact ⟨j,m,big,idx,p,rfl⟩

#print axioms sample_tuple
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
