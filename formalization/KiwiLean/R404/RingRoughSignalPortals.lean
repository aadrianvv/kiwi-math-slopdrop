import KiwiLean.R404.RingRoughSignalPaths

/-! All rational sector experiments, including both colours, form
one countable collection. An arbitrary lower bound on the number of
subdivisions is allowed for each geometry. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

abbrev PortalCutoff := ℚ → ℚ → ℚ → ℕ → ℕ

def portalSignals (R : ℕ → ℝ) (z : ℕ → Site) (L : PortalCutoff) : Set Signal :=
  ⋃ v : ℚ, ⋃ u : ℚ, ⋃ a : ℚ, ⋃ vu : (v:ℝ) < u, ⋃ _ : 0 < (a:ℝ), ⋃ _ : 4*(a:ℝ) < v,
    ⋃ C : ℕ, ⋃ _ : 4 ≤ C, ⋃ m : ℕ, ⋃ _ : L v u a C ≤ m,
      range fun q : Rim.RoadIndex (C*m) => fun n =>
        shiftConfig (z n) ⁻¹' Rim.portalSignal (Rim.portalGrid v u vu) a C m q (R n)

theorem portal_countable (R : ℕ → ℝ) (z : ℕ → Site) (L : PortalCutoff) :
    (portalSignals R z L).Countable := by
  unfold portalSignals
  repeat' refine countable_iUnion (fun _ => ?_)
  exact countable_range _

theorem shifted_portal_measurable (R : ℕ → ℝ) (z : ℕ → Site) (L : PortalCutoff) :
    ∀ E ∈ portalSignals R z L, ∀ n, MeasurableSet (E n) := by
  simp only [portalSignals,mem_iUnion,mem_range]
  rintro _ ⟨v,u,a,vu,_,_,C,_,m,_,q,rfl⟩ n
  exact (portal_measurable ..).preimage (measurePreserving_shiftConfig critical _).measurable

theorem sample_portals {R : ℕ → ℝ} {z : ℕ → Site} {L : PortalCutoff} {G : ℕ → ℝ → Config}
    (read : ∀ E ∈ portalSignals R z L, eventCauchy uniform (fun k => G k ⁻¹' E k)) :
    Rim.PortalReads uniform G R z := by
  intro v u a vu ap wide C cp
  filter_upwards [eventually_ge_atTop (L v u a C)] with m big q
  refine read (fun n => shiftConfig (z n) ⁻¹'
    Rim.portalSignal (Rim.portalGrid v u vu) a C m q (R n)) ?_
  simp only [portalSignals,mem_iUnion,mem_range]
  exact ⟨v,u,a,vu,ap,wide,C,cp,m,big,q,rfl⟩

#print axioms portal_countable
#print axioms sample_portals
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
