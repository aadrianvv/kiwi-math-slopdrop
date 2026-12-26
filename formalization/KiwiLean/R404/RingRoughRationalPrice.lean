import KiwiLean.R404.RingRoughRationalApprox

/-! One countable family of rational boxes determines all the moving
literal crossings, on one common coupling of the fields. No continuity
or uniformity in the rational prices is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {G : ℕ → ℝ → Config}

theorem RationalTest.vote_measurable (T : RationalTest) (n : ℕ) : MeasurableSet (T.vote n) := by
  unfold vote signed
  split
  · exact T.measurable _
  exact (T.measurable _).compl

theorem RationalTest.increasing (T : RationalTest) (n : ℕ) : Monotone (fun u => u ∈ T.vote n) := by
  rw [vote,path,← path_vote]
  exact Probe.increasing ..

theorem RationalTest.read {T : RationalTest} (ok : Reads G T.vote) : Reads G T.path := by
  unfold vote signed at ok
  split at ok
  · exact ok
  simpa only [compl_compl] using ok.neg

theorem Reads.mass {E : Signal} (ok : Reads G E)
    (law : ∀ n, MeasurePreserving (G n) uniform (siteLaw critical))
    (ms : ∀ n, MeasurableSet (E n)) :
    ∃ p : ℝ, Tendsto (fun n => (siteLaw critical).real (E n)) atTop (𝓝 p) := by
  obtain ⟨p,h⟩ := eventCauchy_has_mass uniform ok
  exact ⟨p,h.congr fun n => (law n).measureReal_preimage (ms n).nullMeasurableSet⟩

theorem Literal.read {E : Signal} (h : Literal E)
    (law : ∀ n, MeasurePreserving (G n) uniform (siteLaw critical))
    (tests : ∀ T : RationalTest, Reads G T.vote) : Reads G E := by
  obtain ⟨d,p,q,b,a,w,px,lp,_,qx,lq,_,sub,gap,rfl⟩ := h
  obtain ⟨_,dom⟩ := a.physical
  obtain ⟨_,x⟩ := px.physical
  obtain ⟨_,y⟩ := qx.physical
  have sm : Reads G (openPath d p q b) := by
    apply eventCauchy_approx
    intro ε ep
    obtain ⟨T,k,_,big,price⟩ := rational_approx dom x y w lp lq sub gap b
      (show 0 < ε/3 by positivity)
    have ok := T.read (tests T)
    obtain ⟨_,conv⟩ := ok.mass law T.measurable
    have ms := path_ms d p q b
    refine ⟨_,ok,?_⟩
    filter_upwards [discrepancy ms T.measurable conv big ep price] with n pay
    have valid : MeasurableSet (errors (openPath d p q b n) (T.path n)) :=
      ((ms n).diff (T.measurable n)).union ((T.measurable n).diff (ms n))
    change uniform.real (G n ⁻¹' errors (openPath d p q b n) (T.path n)) ≤ ε
    rw [(law n).measureReal_preimage valid.nullMeasurableSet]
    exact pay
  rw [path_vote]
  unfold signed
  split
  · exact sm
  exact sm.neg
end Banks
open Banks

def RationalPrices := PositivePrices (range RationalTest.vote)

theorem RationalPrices.literal (read : RationalPrices) : LiteralPrices := by
  have ms : ∀ E ∈ range RationalTest.vote, ∀ n, MeasurableSet (E n) := by
    rintro E ⟨T,rfl⟩
    exact T.vote_measurable
  obtain ⟨G,law,ok⟩ := sample_prices read (countable_range _) ms
  apply prices_of_reads _ law
  · exact fun E h => Literal.read h law (fun T => ok _ ⟨T,rfl⟩)
  rintro E ⟨d,p,q,b,_,_,_,_,_,_,_,_,_,_,rfl⟩
  exact vote_measurable _ _ _

#print axioms RationalPrices.literal
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
