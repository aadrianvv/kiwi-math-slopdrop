import KiwiLean.R404.RingRoughRelocatePortal

/-! The remaining tuple input can be taken to be deterministic.
After clipping each pair of labels, any bounded-distance meeting
must give an abundant overlap of the two whole terminals. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def Ready (H : Probe) :=
  H.z = (fun _ => 0) ∧ Canonical H.D ∧ (∃ L, Coherent L H) ∧
    ∀ p ∈ H.crop.P, ∀ q ∈ H.crop.Q, Near p q → Common H

variable {G : ℕ → ℝ → Config}

theorem Complete.ready (ok : Complete G) (charts : DomainCharts)
    {H : Probe} (r : Ready H) : Reads G H.read := by
  obtain ⟨zero,canon,⟨_,h⟩,common⟩ := r
  apply ok.probe charts
  rintro small p hp q hq ⟨_,one,two⟩
  have a := h.crop.2.1 p hp
  have b := h.crop.2.2 q hq
  have lp := a.live one
  have lq := b.live two
  have gap := (a.gap b lp lq).resolve_right (fun m => small (common p hp q hq m))
  exact accessible_vote charts zero canon h.1 a b lp lq
    (gap.long a lp one) (gap.symm.long b lq two) gap
    (fun n => ⟨fun _ hx => (cropped hp n hx).2,fun _ hy => (cropped hq n hy).2⟩)

def ReadyRaster {S : Finset Index} {k : ℕ} (γ δ : ℝ) (T : S → PixelTest)
    (B : Finset Site) (y : Tuple k) :=
  ∀ i (p : Bank k × Bank k), rootQuery (rasterInc γ B y (T i)) p.1 p.2 → Ready (raster γ δ B y (T i) p)

def ReadyShell {k : ℕ} (e γ δ a : ℝ) (y : Tuple k) :=
  ∀ j, ∀ᶠ m : ℕ in atTop, ∀ idx (p : Bank k × Bank k), p.1 ≠ p.2 → Ready (shell e γ δ a y j m idx p)

theorem Complete.tuple (ok : Complete G) (charts : DomainCharts)
    {S : Finset Index} {k : ℕ} {e γ δ a : ℝ} {T : S → PixelTest}
    {B : Finset Site} {y : Tuple k}
    (gp : 0 < γ) (r : ReadyRaster γ δ T B y) (s : ReadyShell e γ δ a y) :
    ∃ L M, PositivePrices (tupleSignals e γ δ a T B y L M) := by
  choose M work using fun j => eventually_atTop.mp (s j)
  let L : Fin k → PortalCutoff := fun _ _ _ _ _ => 1
  refine ⟨L,M,?_⟩
  have ms : ∀ E ∈ tupleSignals e γ δ a T B y L M, ∀ n, MeasurableSet (E n) := by
    simp only [tupleSignals,Set.mem_union,mem_iUnion,mem_range]
    rintro E ((⟨j,h⟩|⟨i,p,rfl⟩)|⟨j,m,_,idx,p,rfl⟩) n
    · exact shifted_portal_measurable _ _ _ E h n
    · unfold rasterSignal paintSignal
      exact gated_measurable ..
    unfold shellSignal bareGate
    exact gated_measurable ..
  apply prices_of_reads ms ok.1
  simp only [tupleSignals,Set.mem_union,mem_iUnion,mem_range]
  rintro E ((⟨j,h⟩|⟨i,p,rfl⟩)|⟨j,m,high,idx,p,rfl⟩)
  · exact ok.portal charts (point_moving gp y j) h
  · by_cases hit : rootQuery (rasterInc γ B y (T i)) p.1 p.2
    · rw [← raster_exact _ _ _ _ _ _ hit]
      exact ok.ready charts (r i p hit)
    have eq : rasterSignal γ δ B y (T i) p = fun _ => ∅ := by
      ext; simp [rasterSignal,paintSignal,hit]
    rw [eq]
    exact eventCauchy_empty uniform
  by_cases hit : p.1 ≠ p.2
  · rw [← shell_exact _ _ _ _ _ _ _ _ _ hit]
    exact ok.ready charts (work j m high idx p hit)
  have eq : shellSignal e γ δ a y j m idx p = fun _ => ∅ := by
    ext; simp [shellSignal,bareGate,not_not.mp hit]
  rw [eq]
  exact eventCauchy_empty uniform

#print axioms Complete.tuple
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
