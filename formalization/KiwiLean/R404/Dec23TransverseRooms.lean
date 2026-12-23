import KiwiLean.R404.Dec23BufferedPathCrossing
import KiwiLean.R404.Dec23TwoColorDrawings
import KiwiLean.R398.Dec23CriticalColorReversal
/-! Genuine physical exclusion of oppositely colored crossings in two
buffered transverse chart rooms. Uses the exactly disjoint centerline
drawings, not the false disjointness of closed black and white tiles. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter Real Metric GPSQuad SquareDuality
open scoped ENNReal Topology

theorem compact_pair_buffer {X:Type*} [MetricSpace X]{A B:Set X}(ac:IsCompact A)(bc:IsCompact B)
    {f:X→ℝ}(fc:Continuous f)(sep:∀a∈A,∀b∈B,f a<f b):
    ∃r>0,∀x∈thickening r A,∀y∈thickening r B,f x<f y:=by
  let V:Set (X×X):={p|f p.1<f p.2}
  have vo:IsOpen V:=isOpen_lt (fc.comp continuous_fst) (fc.comp continuous_snd)
  obtain ⟨r,rp,h⟩:=(ac.prod bc).exists_thickening_subset_open vo (fun p hp=>sep _ hp.1 _ hp.2)
  refine ⟨r,rp,?_⟩
  intro x hx y hy
  obtain ⟨a,ma,da⟩:=mem_thickening_iff.mp hx
  obtain ⟨b,mb,db⟩:=mem_thickening_iff.mp hy
  exact h (mem_thickening_iff.mpr ⟨(a,b),⟨ma,mb⟩,max_lt da db⟩:(x,y)∈thickening r (A×ˢB))

def alignedRooms (φ:Plane≃ₜℝ×ℝ)(P Q:Quad Plane):Prop:=
   (∀u∈side P false,∀v∈rectangle Q,(φ u).1<(φ v).1) ∧
   (∀u∈rectangle Q,∀v∈side P true,(φ u).1<(φ v).1) ∧
   (∀u∈side Q false,∀v∈rectangle P,(φ u).2<(φ v).2) ∧
   (∀u∈rectangle P,∀v∈side Q true,(φ u).2<(φ v).2)

theorem aligned_opposite_impossible {φ:Plane≃ₜℝ×ℝ}{P Q:Quad Plane}(rooms:alignedRooms φ P Q):
    ∀ᶠ R:ℝ in atTop,∀w:Config,¬(crossed (region R w) P ∧ crossed (region R (KiwiLean.R398.flipColors w)) Q):=by
  have C (q:Quad Plane):IsCompact (rectangle q):=coe_rectK q ▸ (rectK q).isCompact
  have T (q:Quad Plane)(b:Bool):IsCompact (side q b):=coe_sideK q b ▸ (sideK q b).isCompact
  obtain ⟨a,ap,A⟩:=compact_pair_buffer (T P false) (C Q) φ.continuous.fst rooms.1
  obtain ⟨b,bp,B⟩:=compact_pair_buffer (C Q) (T P true) φ.continuous.fst rooms.2.1
  obtain ⟨c,cp,C'⟩:=compact_pair_buffer (T Q false) (C P) φ.continuous.snd rooms.2.2.1
  obtain ⟨d,dp,D⟩:=compact_pair_buffer (C P) (T Q true) φ.continuous.snd rooms.2.2.2
  let r:=min (min a b) (min c d)
  have rp:0<r:=lt_min (lt_min ap bp) (lt_min cp dp)
  have la:r≤a:=(min_le_left _ _).trans (min_le_left _ _)
  have lb:r≤b:=(min_le_left _ _).trans (min_le_right _ _)
  have lc:r≤c:=(min_le_right _ _).trans (min_le_left _ _)
  have ld:r≤d:=(min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [eventually_gt_atTop ((4/3:ℝ)/r),eventually_gt_atTop (0:ℝ)] with R late pos w both
  have fine:(4/3:ℝ)/R<r:=(div_lt_iff₀ pos).mpr (by rw [mul_comm];exact (div_lt_iff₀ rp).mp late)
  obtain ⟨x,y,xl,yr,p,hp⟩:=drawn_tube pos fine P w both.1
  obtain ⟨u,v,ub,vt,q,hq⟩:=drawn_tube pos fine Q (KiwiLean.R398.flipColors w) both.2
  obtain ⟨i,j,e⟩:=transverse_paths φ p q
    (fun z=>A _ (thickening_mono la _ xl) _ (thickening_mono la _ (hq z).2))
    (fun z=>B _ (thickening_mono lb _ (hq z).2) _ (thickening_mono lb _ yr))
    (fun z=>C' _ (thickening_mono lc _ ub) _ (thickening_mono lc _ (hp z).2))
    (fun z=>D _ (thickening_mono ld _ (hp z).2) _ (thickening_mono ld _ vt))
  have diss:Disjoint (openSites w) (openSites (KiwiLean.R398.flipColors w)):=by
    apply disjoint_left.mpr
    intro k h k'
    change w k=true at h;change (!w k)=true at k';rw [h] at k';contradiction
  exact disjoint_left.mp (drawn_disjoint pos diss) (hp i).1 (e.symm ▸ (hq j).1)
#print axioms aligned_opposite_impossible
end KiwiLean.R404.Triangular.GPSPlane