import KiwiLean.R404.RingRoughExactRate

/-! Each separated moving observation can be approximated by one
observation at the nearby divisible mesh. The rational domain has
positive width and the two terminal boxes are disjoint. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact
def Usable (T : RationalTest) :=
  ∀ᶠ n in atTop, let d := tile T.domain n
    d.xlo < d.xhi ∧ d.ylo < d.yhi ∧ Disjoint (tile T.src n).sites (tile T.dst n).sites

variable {d p q : Tile}

theorem approx {w u v : Seam.Window} (dom : Limit d w) (a : Limit p u) (b : Limit q v)
    (wide : Wide d) (lp : Live p) (lq : Live q)
    (sub : ∀ n, (p n).sites ⊆ (d n).sites ∧ (q n).sites ⊆ (d n).sites)
    (far : Remote p q) (col : Bool) {ε : ℝ} (ep : 0 < ε) :
    ∃ (T : RationalTest) (k : ℕ → ℕ), Usable T ∧ Tendsto k atTop atTop ∧
      ∀ᶠ n in atTop, (siteLaw critical).real (T.path (index n) \ openPath d p q col n) ≤ ε ∧
        (siteLaw critical).real (openPath d p q col n) ≤ (siteLaw critical).real (T.path (index (k n))) := by
  obtain ⟨m,mp,cost,away⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((small_trouble a b lp lq sub far ep).and (separate lp lq far))).exists
  obtain ⟨A,B,C,s,c,big,inside,first,second,large,left,right⟩ :=
    rational_fit w u v (dom.positive wide) (by positivity : 0 < 1/(m:ℝ))
  have sp : 0 < s := by linarith
  let T : RationalTest := ⟨A,B,C,col⟩
  have h := (limit B).inside (a.grow m) first
  have k := (limit C).inside (b.grow m) second
  refine ⟨T,magnify s,?_,magnify_big sp,?_⟩
  · have size : Positive A.real := by
      obtain ⟨x,y⟩ := dom.positive wide
      obtain ⟨l,r,b,t⟩ := large
      simp only [expand] at l r b t
      exact ⟨lt_of_mul_lt_mul_right (by linarith : A.real.l*s < A.real.r*s) sp.le,
        lt_of_mul_lt_mul_right (by linarith : A.real.b*s < A.real.t*s) sp.le⟩
    filter_upwards [h,k,away,((limit A).xl.add 1).order (limit A).xh size.1,
      ((limit A).yl.add 1).order (limit A).yh size.2] with n x y dist a b
    exact ⟨a,b,dist.mono x y⟩
  filter_upwards [cost,(limit A).inside dom inside,h,k,dom.inside ((limit A).enlarged c sp) large,
    a.inside ((limit B).enlarged c sp) left,b.inside ((limit C).enlarged c sp) right]
    with n pay low m k high x y
  refine ⟨(measureReal_mono (missed_test col low m k)).trans pay.le,?_⟩
  refine (measureReal_mono (translate_test col high x y)).trans ?_
  exact le_of_eq ((measurePreserving_shiftConfig critical _).measureReal_preimage
    (T.measurable _).nullMeasurableSet)

#print axioms approx
end Exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
