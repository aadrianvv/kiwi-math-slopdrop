import KiwiLean.R404.Dec24FrameIndex
import KiwiLean.R404.Dec24BoundaryMetricSource
import Mathlib.Topology.MetricSpace.Closeds
/-! Distance to the filled image is controlled by closeness of the boundary
arcs alone, not by any interior parametrization. The argument works even for
nonsmooth embedded topological disks. -/
noncomputable section
namespace KiwiLean.R404.GPSBoundary
open Set TopologicalSpace Topology GPSQuad unitInterval
open scoped unitInterval
theorem filled_near (f g:C(StdSquare,ℂ)) (ginj:Function.Injective g) (r:ℝ) (rp:0<r)
    (close : ∀ z∈frame,dist (f z) (g z)<r) (x:StdSquare) :
    ∃ w:StdSquare,dist (g x) (f w)<r := by
  by_contra un
  push Not at un
  by_cases b:x∈frame
  · exact (un x).not_gt (by rw [dist_comm];exact close _ b)
  let y := g x
  have outside : y∉range f := by
    rintro ⟨w,eq⟩
    exact (un w).not_gt (by change dist y (f w)<r;rw [eq,dist_self];exact rp)
  let H : C(I×Frame,ℂ) := ⟨fun p=>y-f p.2.val-((p.1:ℝ):ℂ)*(g p.2.val-f p.2.val),by fun_prop⟩
  have nz (p:I×Frame) : H p≠0 := by
    intro eq
    have e : y-f p.2.val = ((p.1:ℝ):ℂ)*(g p.2.val-f p.2.val) := sub_eq_zero.mp eq
    have n := congrArg norm e
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.1.2.1,←dist_eq_norm,←dist_eq_norm] at n
    have lower : dist y (f p.2.val)≤dist (g p.2.val) (f p.2.val) := by
      rw [n];exact mul_le_of_le_one_left dist_nonneg p.1.2.2
    exact (un p.2.val).not_gt (lower.trans_lt (by rw [dist_comm]; exact close _ p.2.2))
  have start : HasLog (fun z=>H (0,z)) := by
    simpa [H] using outside_has_log f y outside
  apply inside_no_log g ginj x b
  convert log_transport H nz start using 1
  ext u
  change g x - g u.val = y-f u.val-((↑(1:I):ℝ):ℂ)*(g u.val-f u.val)
  simp [y]

/-- The nonempty compact image in an arbitrary isometric copy of the real
plane. This is continuous (indeed nonexpansive in the GPS gauge below). -/
def filled {X : Type*} [TopologicalSpace X] (F:BoundaryTest X) : NonemptyCompacts X :=
  ⟨⟨range F.raw.val,isCompact_range F.raw.val.continuous⟩,range_nonempty _⟩
def marked {X : Type*} [TopologicalSpace X] (b:Bool) (F:BoundaryTest X) : NonemptyCompacts X :=
  ⟨⟨range (fun t:Horiz=>F.raw.val (horizontalEnd b,t)),isCompact_range (F.raw.val.continuous.comp (continuous_const.prodMk continuous_id))⟩,
    range_nonempty _⟩

theorem filled_dist_le {X : Type*} [MetricSpace X] (χ:X≃ᵢℂ) (F G:BoundaryTest X)
    {r:ℝ}(rp:0<r)(w:within F G r) : dist (filled F) (filled G)≤r := by
  obtain ⟨h,hh⟩ := w
  let f : C(StdSquare,ℂ) := ⟨fun z=>χ (F.raw.val z),χ.continuous.comp F.raw.val.continuous⟩
  let g : C(StdSquare,ℂ) := ⟨fun z=>χ (G.raw.val (h.homeo z)),χ.continuous.comp (G.raw.val.continuous.comp h.homeo.continuous)⟩
  have near (z:StdSquare)(hz:z∈frame) : dist (f z) (g z)<r := by simpa [f,g,χ.isometry.dist_eq] using hh z hz
  change Metric.hausdorffDist (range F.raw.val) (range G.raw.val)≤r
  apply Metric.hausdorffDist_le_of_mem_dist rp.le
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,e⟩ := filled_near g f (χ.injective.comp F.raw.2) r rp (fun z hz=>by rw [dist_comm];exact near z hz) x
    exact ⟨_,mem_range_self (h.homeo y),(by simpa [f,g,χ.isometry.dist_eq] using e.le)⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,e⟩ := filled_near f g (χ.injective.comp (G.raw.2.comp h.homeo.injective)) r rp near (h.homeo.symm x)
    exact ⟨_, mem_range_self y,(by simpa [f,g,χ.isometry.dist_eq] using e.le)⟩

theorem marked_dist_le {X : Type*} [MetricSpace X] (F G:BoundaryTest X) (b:Bool)
    {r:ℝ}(rp:0<r)(w:within F G r) : dist (marked b F) (marked b G)≤r := by
  obtain ⟨h,hh⟩ := w
  change Metric.hausdorffDist (range _) (range _)≤r
  apply Metric.hausdorffDist_le_of_mem_dist rp.le
  · rintro _ ⟨t,rfl⟩
    let x := (horizontalEnd b,t)
    have mem : x∈markSide b := mem_range_self _
    obtain ⟨v,e⟩ := h.marked_onto b ▸ (mem_image_of_mem h.homeo mem)
    change (horizontalEnd b,v)=h.homeo x at e
    refine ⟨_,mem_range_self v,?_⟩
    change dist (F.raw.val x) (G.raw.val (horizontalEnd b,v))≤r
    rw [e];exact (hh x (side_in_frame b mem)).le
  · rintro _ ⟨t,rfl⟩
    let x := (horizontalEnd b,t)
    have tar : x∈markSide b := mem_range_self _
    obtain ⟨_,⟨v,rfl⟩,e⟩ := (h.marked_onto b).symm ▸ tar
    change h.homeo (horizontalEnd b,v)=x at e
    refine ⟨_,mem_range_self v,?_⟩
    change dist (G.raw.val x) (F.raw.val (horizontalEnd b,v))≤r
    rw [←e,dist_comm];exact (hh _ (side_in_frame b (mem_range_self _))).le

private theorem continuity_of_nonexpanding {X Y:Type*} [MetricSpace X] [PseudoMetricSpace Y]
    (k:BoundaryTest X→Y)(bnd:∀ F G r,0<r→within F G r→dist (k F) (k G)≤r) :
    Continuous k := by
  apply continuous_def.mpr
  intro U op F hf
  obtain ⟨d,dp,bd⟩ := Metric.isOpen_iff.mp op (k F) hf
  refine ⟨d/2,by positivity,fun G g=>bd ?_⟩
  change dist (k G) (k F)<d
  rw [dist_comm]
  exact (bnd F G _ (half_pos dp) g).trans_lt (half_lt_self dp)

theorem continuous_filled {X:Type*}[MetricSpace X] (χ:X≃ᵢℂ) : Continuous (filled (X:=X)) :=
  continuity_of_nonexpanding filled (fun F G _ p h=>filled_dist_le χ F G p h)
theorem continuous_marked {X:Type*}[MetricSpace X] (b:Bool) : Continuous (marked (X:=X) b) :=
  continuity_of_nonexpanding (marked b) (fun F G _ p h=>marked_dist_le F G b p h)
#print axioms filled_near
#print axioms continuous_filled
end KiwiLean.R404.GPSBoundary
