import KiwiLean.R404.Dec23GPSQuadComparison
import Mathlib.Topology.MetricSpace.Thickening

/-! The robust quad order has literal, strictly positive metric margins.
Any compact colored continuum crossing the metric neighborhood of Q and
approaching both sides already crosses q itself. In particular, a
positive guard alarm forces the stronger almost-crossing discrepancy of
GPS Prop. 8.6, not a possibly microscopic failure at a fixed side. -/
noncomputable section
open Real Set TopologicalSpace Filter Metric
open scoped Topology
namespace KiwiLean.R404.GPSQuad
variable {X : Type*} [MetricSpace X]

def almostCrossed (V : Set X) (r : ℝ) (Q : Quad X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ IsPreconnected K ∧ K ⊆ thickening r (rectangle Q) ∩ V ∧
    (K ∩ thickening r (side Q false)).Nonempty ∧ (K ∩ thickening r (side Q true)).Nonempty

theorem Robust.almost_controls {q Q : Quad X} (ord : Robust q Q) :
    ∃ r>0, ∀ V : Set X, almostCrossed V r Q → crossed V q := by
  have sideC (b) : IsCompact (side Q b) := coe_sideK Q b ▸ (sideK Q b).isCompact
  have rectC : IsCompact (rectangle Q) := coe_rectK Q ▸ (rectK Q).isCompact
  obtain ⟨a,pa,low⟩ := (sideC false).exists_thickening_subset_open
    (isOpen_lt q.chart.continuous.fst (continuous_const (y:=q.left))) (fun x hx => ord.1 x hx)
  obtain ⟨b,pb,high⟩ := (sideC true).exists_thickening_subset_open
    (isOpen_lt (continuous_const (y:=q.right)) q.chart.continuous.fst) (fun x hx => ord.2.1 x hx)
  obtain ⟨d,pd,wide⟩ := rectC.exists_thickening_subset_open
    (isOpen_lt q.chart.continuous.snd.abs (continuous_const (y:=q.halfWidth))) (fun x hx => ord.2.2 x hx)
  let r := min a (min b d)
  have lr : r≤a := min_le_left _ _
  have br : r≤b := (min_le_right _ _).trans (min_le_left _ _)
  have dr : r≤d := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,lt_min pa (lt_min pb pd),?_⟩
  rintro V ⟨K,kc,kn,sub,⟨l,lk,ls⟩,h,hk,hs⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp kc
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp kn
  let height (x : K) := (q.chart x.val).1
  have cn : Continuous height := (q.chart.continuous.comp continuous_subtype_val).fst
  obtain ⟨H,HC,HN,band,⟨v,hv,ve⟩,w,hw,we⟩ := GPSContinuum.strip_component cn q.left_lt_right
    ⟨⟨l,lk⟩,(low (thickening_mono lr _ ls)).le⟩ ⟨⟨h,hk⟩,(high (thickening_mono br _ hs)).le⟩
  have lateral (x : K) : |(q.chart x.val).2|≤q.halfWidth := (wide (thickening_mono dr _ (sub x.prop).1)).le
  refine ⟨Subtype.val '' H,HC.image continuous_subtype_val,HN.isPreconnected.image _ continuous_subtype_val.continuousOn,
    ?_,⟨v,mem_image_of_mem _ hv,ve,lateral v⟩,w,mem_image_of_mem _ hw,we,lateral w⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨⟨(band hx).1,(band hx).2,lateral x⟩,(sub x.prop).2⟩

#print axioms Robust.almost_controls
end KiwiLean.R404.GPSQuad
