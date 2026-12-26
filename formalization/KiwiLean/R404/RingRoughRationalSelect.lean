import KiwiLean.R404.RingRoughRationalScale

/-! First round the terminal apertures outward between strict bounds.
Then choose a dilation sufficiently close to one and a rational
inner box that covers the original domain after this dilation. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def padWindow (w : Seam.Window) (a : ℝ) : Seam.Window :=
  ⟨w.l-a,w.r+a,w.b-a,w.t+a⟩

def expand (c : ℝ × ℝ) (s : ℝ) (w : Seam.Window) : Seam.Window :=
  ⟨w.l*s+c.1*(1-s),w.r*s+c.1*(1-s),w.b*s+c.2*(1-s),w.t*s+c.2*(1-s)⟩

theorem outward (w : Seam.Window) {e : ℝ} (ep : 0 < e) :
    ∃ a : RationalWindow, Strict w a.real ∧ Strict a.real (padWindow w e) := by
  obtain ⟨l,x1,x2⟩ := exists_rat_btwn (show w.l-e < w.l by linarith)
  obtain ⟨r,y1,y2⟩ := exists_rat_btwn (show w.r < w.r+e by linarith)
  obtain ⟨b,z1,z2⟩ := exists_rat_btwn (show w.b-e < w.b by linarith)
  obtain ⟨t,t1,t2⟩ := exists_rat_btwn (show w.t < w.t+e by linarith)
  exact ⟨⟨l,r,b,t⟩,⟨x2,y1,z2,t1⟩,x1,y2,z1,t2⟩

theorem Strict.expand_near {a b : Seam.Window} (h : Strict a b) (c : ℝ × ℝ) :
    ∀ᶠ s in 𝓝[>] (1:ℝ), Strict a (expand c s b) := by
  have sm (x y : ℝ) : Tendsto (fun s : ℝ => x*s+y*(1-s)) (𝓝[>] 1) (𝓝 x) := by
    have t : Tendsto (fun s : ℝ => x*s+y*(1-s)) (𝓝[>] 1) (𝓝 (x*1+y*(1-1))) :=
      (show Continuous (fun s : ℝ => x*s+y*(1-s)) by fun_prop).continuousWithinAt
    simpa using t
  exact ((sm b.l c.1).eventually_lt_const h.1).and
    (((sm b.r c.1).eventually_const_lt h.2.1).and
      (((sm b.b c.2).eventually_lt_const h.2.2.1).and
        ((sm b.t c.2).eventually_const_lt h.2.2.2)))

theorem inward_axis {l r c s : ℝ} (lc : l < c) (cr : c < r) (big : 1 < s) :
    ∃ a b : ℚ, l < a ∧ (b:ℝ) < r ∧ (a:ℝ)*s+c*(1-s) < l ∧ r < (b:ℝ)*s+c*(1-s) := by
  have sp : 0 < s := by linarith
  have lt : l < (l-c*(1-s))/s := (lt_div_iff₀ sp).mpr (by nlinarith)
  have gt : (r-c*(1-s))/s < r := (div_lt_iff₀ sp).mpr (by nlinarith)
  obtain ⟨a,x,y⟩ := exists_rat_btwn lt
  obtain ⟨b,z,t⟩ := exists_rat_btwn gt
  exact ⟨a,b,x,t,by linarith [(lt_div_iff₀ sp).mp y],by linarith [(div_lt_iff₀ sp).mp z]⟩

theorem rational_fit (d p q : Seam.Window) (wide : Positive d) {e : ℝ} (ep : 0 < e) :
    ∃ (A B C : RationalWindow) (s : ℝ) (c : ℝ × ℝ), 1 < s ∧ Strict A.real d ∧
      Strict B.real (padWindow p e) ∧ Strict C.real (padWindow q e) ∧
      Strict d (expand c s A.real) ∧ Strict p (expand c s B.real) ∧ Strict q (expand c s C.real) := by
  obtain ⟨x,l,r⟩ := exists_between wide.1
  obtain ⟨y,b,t⟩ := exists_between wide.2
  obtain ⟨B,hp,bp⟩ := outward p ep
  obtain ⟨C,hq,cq⟩ := outward q ep
  obtain ⟨s,a,h,k⟩ := ((show ∀ᶠ s in 𝓝[>] (1:ℝ), 1 < s from self_mem_nhdsWithin).and
    ((hp.expand_near (x,y)).and (hq.expand_near (x,y)))).exists
  have big : 1 < s := a
  obtain ⟨u,v,lu,rv,ul,vr⟩ := inward_axis l r big
  obtain ⟨i,j,bi,tj,ib,jt⟩ := inward_axis b t big
  exact ⟨⟨u,v,i,j⟩,B,C,s,(x,y),big,⟨lu,rv,bi,tj⟩,bp,cq,⟨ul,vr,ib,jt⟩,h,k⟩

#print axioms rational_fit
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
