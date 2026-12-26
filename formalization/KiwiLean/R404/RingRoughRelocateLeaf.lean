import KiwiLean.R404.RingRoughRelocateClip

/-! The countable rational coupling stays sufficient after every
moving lattice translation with a scaled limit. The transposed
child observations are already included in the accessible families. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {G : ℕ → ℝ → Config} {E : Signal}

theorem Complete.room (ok : Complete G) (charts : DomainCharts)
    (test : RoomSignal E) : Reads G E := by
  obtain ⟨_,_,valid,pass⟩ := test.boxes charts
  exact pass G ok.1 (fun _ h => ok.rectangle (valid _ h))

theorem Complete.leaf (ok : Complete G) (charts : DomainCharts) (test : Leaf E) : Reads G E := by
  obtain ⟨R,pass⟩ := test.room
  exact pass G ok.1 (fun m h => ok.room charts ⟨R,m,h,rfl⟩)

theorem Complete.accessible (ok : Complete G) (charts : DomainCharts)
    (test : Accessible E) : Reads G E := by
  obtain ⟨_,_,valid,pass⟩ := test
  exact pass G ok.1 (fun _ h => ok.leaf charts (valid _ h))

def atCenter (G : ℕ → ℝ → Config) (z : ℕ → Site) :=
  fun n => shiftConfig (z n) ∘ G n

theorem Complete.shift (ok : Complete G) {z : ℕ → Site} (h : Moving z) :
    Complete (atCenter G z) :=
  by
    constructor
    · intro n
      exact (measurePreserving_shiftConfig critical (z n)).comp (ok.1 n)
    intro D e
    have he := ok.2 (located z D) (Literal.locate h e)
    unfold Reads atCenter
    simp only [Set.preimage_comp]
    exact he

end Banks
open Banks

theorem RationalPrices.complete (read : RationalPrices) : ∃ G, Complete G := by
  have ms : ∀ E ∈ range RationalTest.vote, ∀ n, MeasurableSet (E n) := by
    rintro E ⟨T,rfl⟩
    exact T.vote_measurable
  obtain ⟨G,law,ok⟩ := sample_prices read (countable_range _) ms
  exact ⟨G,law,fun _ h => h.read law (fun T => ok _ ⟨T,rfl⟩)⟩

#print axioms RationalPrices.complete
#print axioms Complete.shift
#print axioms Complete.accessible
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
