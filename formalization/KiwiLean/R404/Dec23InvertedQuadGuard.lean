import KiwiLean.R404.Dec23PhysicalDualCover
import KiwiLean.R404.Dec23TransverseRooms
import KiwiLean.R404.Dec23PolarMargin
/-! Flip one macroscopic guard using TWO separated perpendicular charts.
The two tests of the other color are robustly ordered, so contradiction
separates the other two states by a strictly positive metric distance,
uniformly even when their meshes differ. No continuity of a hard chart
indicator under a proposed continuum law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter Real Metric GPSQuad GPSHereditary SquareDuality
open scoped ENNReal Topology

theorem transverse_polar (q:Quad Plane){t:ℝ}(tp:0<t):alignedRooms q.chart q (polar q t):=by
  have mp:=margin_pos q tp
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx y hy;have X:(q.chart x).1=q.left:=hx.1
    have low:=(polar_box q t y).mp hy |>.2.2.1
    linarith only [X,low,mp]
  · intro y hy x hx;have X:(q.chart x).1=q.right:=hx.1
    have high:=(polar_box q t y).mp hy |>.2.2.2
    linarith only [X,high,mp]
  · intro x hx y hy;have X:=polar_side q t false hx
    change (q.chart x).2= -(q.halfWidth+margin q t) at X
    have low:=(abs_le.mp hy.2.2).1
    linarith only [X,low,mp]
  · intro y hy x hx;have X:=polar_side q t true hx
    change (q.chart x).2=q.halfWidth+margin q t at X
    have high:=(abs_le.mp hy.2.2).2
    linarith only [X,high,mp]

theorem robust_metric_apart {p q:Quad Plane}(ord:Robust p q):
    ∃a>0,∀x y:State,q∈x.crossed→p∉y.crossed→a≤dist x y:=by
  let V:=GPSHereditary.hit (r:=Robust) {z:Quad Plane|Robust p z}
  have vo:IsOpen V:=isOpen_hit (OpenUpper.above_open p)
  have incl:{x:State|q∈x.crossed}⊆V:=fun _ h=>⟨q,ord,h⟩
  obtain ⟨a,ap,tube⟩:=(fixed_crossing_closed q).isCompact.exists_thickening_subset_open vo incl
  refine ⟨a,ap,?_⟩
  intro x y yes no
  by_contra! close
  obtain ⟨z,rel,hz⟩:=tube (mem_thickening_iff.mpr ⟨x,yes,(dist_comm y x).trans_lt close⟩:y∈thickening a {v:State|q∈v.crossed})
  exact no (y.lower rel hz)

theorem inverted_guard {p q:Quad Plane}(ord:Robust p q):
    ∃a>0,∃n:ℕ,∀R:ℝ,(n:ℝ)≤R→∀S:ℝ,(n:ℝ)≤S→∀(rp:0<R)(sp:0<S)(w v:Config),
      q∈(encode R rp w).crossed→p∉(encode S sp v).crossed→
      a≤dist (encode R rp (KiwiLean.R398.flipColors w)) (encode S sp (KiwiLean.R398.flipColors v)):=by
  obtain ⟨s,t,sp,_,_,inner,polarOrd⟩:=two_middle_quads ord
  obtain ⟨a,ap,apart⟩:=robust_metric_apart polarOrd
  obtain ⟨T,fee⟩:=eventually_atTop.mp (aligned_opposite_impossible (transverse_polar q sp))
  refine ⟨a,ap,⌈T⌉₊,?_⟩
  intro R nr S _ rp xp w v yes no
  have notA:polar q s∉(encode R rp (KiwiLean.R398.flipColors w)).crossed:=
    fun h=>fee R ((Nat.le_ceil T).trans nr) w ⟨yes,h⟩
  have yesB:polar q t∈(encode S xp (KiwiLean.R398.flipColors v)).crossed:=by
    rcases physical_dual_cover xp (padded q t) v with a|b
    · exact (no (inner.pull_crossing a)).elim
    · exact b
  rw [dist_comm];exact apart _ _ yesB notA

#print axioms inverted_guard
end KiwiLean.R404.Triangular.GPSPlane