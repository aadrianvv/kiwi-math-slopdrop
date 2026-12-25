import KiwiLean.R404.Dec25CorridorMixedRectangle
import KiwiLean.R404.Dec25CorridorSnappedLeaf
import KiwiLean.R404.Dec25CorridorElbowOracle

/-! Limit rectangles and true nonempty/empty clipping strata for site
patches created during a latched split. A terminal lying only on a
shared integer layer need not have positive area. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory KiwiLean.R404.GPSRoom
open scoped Topology Classical

def StableClip (P D:ℕ→Rect):Prop:=
   (∀ᶠ n in atTop,((P n).clip (D n)).sites.Nonempty) ∨ ∀ᶠ n in atTop,((P n).clip (D n)).sites=∅

theorem box_port_limits (R:ℕ→ℝ)(c:ℕ→Site)(r:ℕ→ℕ){k:ℝ×ℝ}{d:ℝ}
    (cx:Tendsto (fun n=>((c n).1:ℝ)/R n) atTop (𝓝 k.1))
    (cy:Tendsto (fun n=>((c n).2:ℝ)/R n) atTop (𝓝 k.2))
    (rr:Tendsto (fun n=>(r n:ℝ)/R n) atTop (𝓝 d)):
    PortLimit R (fun n=>Rect.box (c n) (r n)) (k.1-d,k.2-d) (k.1+d,k.2+d):=by
  constructor
  · simpa only [Rect.box,Int.cast_sub,Int.cast_natCast,sub_div] using cx.sub rr
  · simpa only [Rect.box,Int.cast_add,Int.cast_natCast,add_div] using cx.add rr
  · simpa only [Rect.box,Int.cast_sub,Int.cast_natCast,sub_div] using cy.sub rr
  · simpa only [Rect.box,Int.cast_add,Int.cast_natCast,add_div] using cy.add rr

theorem stable_clip_from_center (D:ℕ→Rect)(c:ℕ→Site)(r w:ℕ→ℕ)(X Y:ℕ→Finset ℤ)
    (wide:∀ᶠ n in atTop,r n≤w n)
    (sets:∀ᶠ n in atTop,FixedBy (X n) (Y n) (D n).sites)
    (clear:∀ᶠ n in atTop,offLevels (X n) (c n).1 (w n) ∧ offLevels (Y n) (c n).2 (w n))
    (prop:Prop)(center:∀ᶠ n in atTop,c n∈(D n).sites ↔ prop):
    StableClip (fun n=>Rect.box (c n) (r n)) D:=by
  by_cases hit:prop
  · left
    filter_upwards [center] with n atC
    rw [Rect.clip_sites,Rect.box_sites]
    exact ⟨c n,(show latticeDist (c n) (c n)≤r n by rw [latticeDist_self];omega),atC.mpr hit⟩
  right
  filter_upwards [wide,sets,clear,center] with n wid S C h
  rw [Rect.clip_sites,Rect.box_sites]
  apply eq_empty_iff_forall_notMem.mpr
  intro p haveP
  exact hit (h.mp ((stable_tile S C.1 C.2 ((show latticeDist _ p≤r n from haveP.1).trans wid)).mp haveP.2))

theorem elbow_rectangle_limits (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (D:ℕ→Rect)(c:ℕ→Site){lo hi z:ℝ×ℝ}(dl:PortLimit R D lo hi)
    (cx:Tendsto (fun n=>((c n).1:ℝ)/R n) atTop (𝓝 z.1))
    (cy:Tendsto (fun n=>((c n).2:ℝ)/R n) atTop (𝓝 z.2))(q:Quadrant)(side:Bool):
    ∃a b:ℝ×ℝ,PortLimit R (fun n=>elbowRect (D n) (c n) q side) a b:=by
  have one:=scaled_constant R inf 1
  have ex:Tendsto (fun n=>(((c n).1+1:ℤ):ℝ)/R n) atTop (𝓝 z.1):=by
    simpa only [Int.cast_add,Int.cast_one,add_div,add_zero] using cx.add one
  have ey:Tendsto (fun n=>(((c n).2+1:ℤ):ℝ)/R n) atTop (𝓝 z.2):=by
    simpa only [Int.cast_add,Int.cast_one,add_div,add_zero] using cy.add one
  cases side
  · cases h:q.1
    · exact ⟨lo,(min hi.1 z.1,hi.2),by
        constructor
        · simpa only [elbowRect,h,Bool.false_eq_true,ite_false] using dl.xl
        · simpa only [elbowRect,h,Bool.false_eq_true,ite_false,Int.cast_min,min_div_div_right (rp _).le] using dl.xh.min cx
        · simpa only [elbowRect,h,Bool.false_eq_true,ite_false] using dl.yl
        · simpa only [elbowRect,h,Bool.false_eq_true,ite_false] using dl.yh⟩
    exact ⟨(max lo.1 z.1,lo.2),hi,by
      constructor
      · simpa only [elbowRect,h,Bool.false_eq_true,ite_false,ite_true,Int.cast_max,max_div_div_right (rp _).le] using dl.xl.max ex
      · simpa only [elbowRect,h,Bool.false_eq_true,ite_false,ite_true] using dl.xh
      · simpa only [elbowRect,h,Bool.false_eq_true,ite_false,ite_true] using dl.yl
      · simpa only [elbowRect,h,Bool.false_eq_true,ite_false,ite_true] using dl.yh⟩
  cases h:q.2
  · exact ⟨lo,(hi.1,min hi.2 z.2),by
      constructor
      · simpa only [elbowRect,h,Bool.false_eq_true,ite_false,ite_true] using dl.xl
      · simpa only [elbowRect,h,Bool.false_eq_true,ite_false,ite_true] using dl.xh
      · simpa only [elbowRect,h,Bool.false_eq_true,ite_false,ite_true] using dl.yl
      · simpa only [elbowRect,h,Bool.false_eq_true,ite_false,ite_true,Int.cast_min,min_div_div_right (rp _).le] using dl.yh.min cy⟩
  exact ⟨(lo.1,max lo.2 z.2),hi,by
    constructor
    · simpa only [elbowRect,h,ite_true] using dl.xl
    · simpa only [elbowRect,h,ite_true] using dl.xh
    · simpa only [elbowRect,h,ite_true,Int.cast_max,max_div_div_right (rp _).le] using dl.yl.max ey
    · simpa only [elbowRect,h,ite_true] using dl.yh⟩

#print axioms box_port_limits
#print axioms stable_clip_from_center
#print axioms elbow_rectangle_limits
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

