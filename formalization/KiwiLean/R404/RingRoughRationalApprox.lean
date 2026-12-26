import KiwiLean.R404.RingRoughRationalBracket

/-! The magnification comparison requires only convergence of the
single fixed test's probability. Its shifted realization need not be
part of the coupling used to read the terminal events. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {d p q : Tile}

theorem rational_approx {w u v : Seam.Window} (dom : Limit d w) (a : Limit p u) (b : Limit q v)
    (wide : Wide d) (lp : Live p) (lq : Live q)
    (sub : ∀ n, (p n).sites ⊆ (d n).sites ∧ (q n).sites ⊆ (d n).sites)
    (far : Remote p q) (col : Bool) {ε : ℝ} (ep : 0 < ε) :
    ∃ (T : RationalTest) (k : ℕ → ℕ), T.color = col ∧ Tendsto k atTop atTop ∧
      ∀ᶠ n in atTop, (siteLaw critical).real (T.path n \ openPath d p q col n) ≤ ε ∧
        (siteLaw critical).real (openPath d p q col n) ≤ (siteLaw critical).real (T.path (k n)) := by
  obtain ⟨m,mp,cost⟩ := ((eventually_gt_atTop (0:ℕ)).and (small_trouble a b lp lq sub far ep)).exists
  obtain ⟨A,B,C,s,c,big,inside,first,second,large,left,right⟩ :=
    rational_fit w u v (dom.positive wide) (by positivity : 0 < 1/(m:ℝ))
  have sp : 0 < s := by linarith
  let T : RationalTest := ⟨A,B,C,col⟩
  refine ⟨T,magnify s,rfl,magnify_big sp,?_⟩
  filter_upwards [cost,A.rate.inside dom inside,B.rate.inside (a.grow m) first,
    C.rate.inside (b.grow m) second,dom.inside (A.rate.enlarged c sp) large,
    a.inside (B.rate.enlarged c sp) left,b.inside (C.rate.enlarged c sp) right]
    with n pay low h k high x y
  refine ⟨(measureReal_mono (missed_test col low h k)).trans pay.le,?_⟩
  refine (measureReal_mono (translate_test col high x y)).trans ?_
  exact le_of_eq ((measurePreserving_shiftConfig critical _).measureReal_preimage
    (T.measurable _).nullMeasurableSet)

theorem discrepancy {E F : Signal} (me : ∀ n, MeasurableSet (E n))
    (mf : ∀ n, MeasurableSet (F n)) {p : ℝ}
    (conv : Tendsto (fun n => (siteLaw critical).real (F n)) atTop (𝓝 p))
    {k : ℕ → ℕ} (big : Tendsto k atTop atTop) {ε : ℝ} (ep : 0 < ε)
    (comp : ∀ᶠ n in atTop, (siteLaw critical).real (F n \ E n) ≤ ε/3 ∧
      (siteLaw critical).real (E n) ≤ (siteLaw critical).real (F (k n))) :
    ∀ᶠ n in atTop, (siteLaw critical).real (errors (E n) (F n)) ≤ ε := by
  have sm := (conv.comp big).sub conv
  filter_upwards [comp,sm.eventually_lt_const (show p-p < ε/3 by linarith)]
    with n price near
  have e := measureReal_sdiff_add_inter (μ:=siteLaw critical) (s:=E n) (mf n)
  have f := measureReal_sdiff_add_inter (μ:=siteLaw critical) (s:=F n) (me n)
  rw [inter_comm (F n)] at f
  simp only [Function.comp_apply] at near
  apply (measureReal_union_le ..).trans
  linarith only [e,f,near,price.1,price.2]

#print axioms rational_approx
#print axioms discrepancy
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
