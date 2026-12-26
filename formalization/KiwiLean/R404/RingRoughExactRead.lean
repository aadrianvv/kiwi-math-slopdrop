import KiwiLean.R404.RingRoughExactApprox

/-! Joint probabilities on the divisible meshes control arbitrary
moving paths at the original meshes. The comparison never couples a
path to its translated copy at a different scale. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact
def tests : Set Signal := (fun T : RationalTest => T.vote ∘ index) '' {T | Usable T}

theorem complete (pay : PositivePrices tests) : ∃ G, Complete G := by
  have ct : tests.Countable := (countable_range _).mono (image_subset_range _ _)
  have ms : ∀ E ∈ tests, ∀ n, MeasurableSet (E n) := by
    rintro E ⟨T,_,rfl⟩ n
    exact T.vote_measurable _
  obtain ⟨G,law,ok⟩ := sample_prices pay ct ms
  refine ⟨G,law,?_⟩
  rintro E ⟨d,p,q,b,a,w,px,lp,_,qx,lq,_,sub,gap,rfl⟩
  obtain ⟨_,dom⟩ := a.physical
  obtain ⟨_,x⟩ := px.physical
  obtain ⟨_,y⟩ := qx.physical
  have sm : Reads G (openPath d p q b) := by
    apply eventCauchy_approx
    intro ε ep
    obtain ⟨T,k,good,big,price⟩ := approx dom x y w lp lq sub gap b
      (show 0 < ε/3 by positivity)
    have read : Reads G (T.path ∘ index) := by
      have r := ok (T.vote ∘ index) ⟨T,good,rfl⟩
      unfold RationalTest.vote signed at r
      split at r
      · exact r
      exact Reads.reverse_neg r
    have mt : ∀ n, MeasurableSet ((T.path ∘ index) n) := fun _ => T.measurable _
    obtain ⟨_,conv⟩ := read.mass law mt
    have me := path_ms d p q b
    refine ⟨_,read,?_⟩
    filter_upwards [discrepancy me mt conv big ep price] with n small
    have valid : MeasurableSet (errors (openPath d p q b n) ((T.path ∘ index) n)) :=
      ((me n).diff (mt n)).union ((mt n).diff (me n))
    change uniform.real (G n ⁻¹' errors (openPath d p q b n) ((T.path ∘ index) n)) ≤ ε
    rw [(law n).measureReal_preimage valid.nullMeasurableSet]
    exact small
  rw [path_vote]
  unfold signed
  split
  · exact sm
  exact sm.neg

#print axioms complete
end Exact

theorem Complete.prices {G} (law : Complete G) : LiteralPrices := by
  apply prices_of_reads _ law.1 law.2
  rintro E ⟨d,p,q,b,_,_,_,_,_,_,_,_,_,_,rfl⟩
  exact vote_measurable _ _ _

#print axioms Complete.prices
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
