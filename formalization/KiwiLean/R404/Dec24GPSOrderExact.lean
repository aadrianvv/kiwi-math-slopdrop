import KiwiLean.R404.Dec24GPSLiteralBoundaryMetric
import KiwiLean.R404.Dec24FullEmbeddedColoredState
/-! Published (non-strict and strict) quad order as the literal order on
*individual crossings*. Neighborhoods below are balls in the same GPS
boundary gauge; the strict order is not assumed to be a colored-event
domination valid only for a particular percolation law. -/
noncomputable section
namespace KiwiLean.R404.GPSBoundary
open Set Topology GPSQuad
variable {X:Type*} [MetricSpace X]
def crossingOf (F:BoundaryTest X) (K:Set X) : Prop :=
  IsCompact K ∧ IsPreconnected K ∧ K ⊆ range F.raw.val ∧
  (K ∩ range (fun t:Horiz=>F.raw.val (horizontalEnd false,t))).Nonempty ∧
  (K ∩ range (fun t:Horiz=>F.raw.val (horizontalEnd true,t))).Nonempty
theorem colored_iff_exists (F:BoundaryTest X)(V:Set X) :
    embeddedCrossed V F.raw ↔ ∃ K,crossingOf F K ∧ K⊆V := by
  constructor
  · rintro ⟨K,cp,con,inC,l,r⟩
    exact ⟨K,⟨cp,con,fun _ h=>(inC h).1,l,r⟩,fun _ h=>(inC h).2⟩
  · rintro ⟨K,⟨cp,con,im,l,r⟩,col⟩
    exact ⟨K,cp,con,fun _ h=>⟨im h,col h⟩,l,r⟩
theorem order_iff_each_crossing_contains (F G:BoundaryTest X) :
    embeddedOrder F.raw G.raw ↔ ∀ K,crossingOf G K → ∃ A,crossingOf F A ∧ A⊆K := by
  constructor
  · intro h K g
    apply (colored_iff_exists _ _).mp
    exact h K ((colored_iff_exists _ _).mpr ⟨K,g,Subset.rfl⟩)
  · intro h V c
    obtain ⟨K,w,col⟩ := (colored_iff_exists _ _).mp c
    obtain ⟨A,a,ak⟩ := h K w
    exact (colored_iff_exists _ _).mpr ⟨A,a,ak.trans col⟩

theorem within_refl (F:BoundaryTest X){r:ℝ}(p:0<r) : within F F r := ⟨identityReparam,fun z _=>by change dist (F.raw.val z) (F.raw.val z)<r;simpa using p⟩
theorem within_comp {F G H:BoundaryTest X}{r s:ℝ}(fg:within F G r)(gh:within G H s) : within F H (r+s) := by
  obtain ⟨a,ah⟩ := fg;obtain ⟨b,bh⟩ := gh
  let c := a.homeo.trans b.homeo
  have fixes (i j:Bool) : c (corner i j)=corner i j := by simp [c,a.fixes,b.fixes]
  refine ⟨ofCornerFixed c fixes,fun z hz=>?_⟩
  change dist (F.raw.val z) (H.raw.val (b.homeo (a.homeo z))) < r+s
  exact (dist_triangle _ (G.raw.val (a.homeo z)) _).trans_lt
    (add_lt_add (ah z hz) (bh _ (a.frame_onto ▸ mem_image_of_mem a.homeo hz)))
theorem isOpen_within (F:BoundaryTest X) (r:ℝ) : IsOpen {G:BoundaryTest X|within F G r} := by
  intro G hf
  obtain ⟨s,hs,sr⟩ := exists_between ((within_iff_gauge_lt _ _ _).mp hf)
  refine ⟨r-s,sub_pos.mpr sr,?_⟩
  intro H hh
  have add : s+(r-s)=r := by ring
  change within F H r
  simpa only [add] using within_comp ((within_iff_gauge_lt _ _ _).mpr hs) hh

theorem strict_iff_all_nearby_crossings (F G:BoundaryTest X) :
    (F,G)∈interior {p:BoundaryTest X×BoundaryTest X|embeddedOrder p.1.raw p.2.raw} ↔
    ∃ r>0,∀ A B,gauge F A<r → gauge G B<r → ∀ K,crossingOf B K → ∃ L,crossingOf A L ∧ L⊆K := by
  constructor
  · intro h
    obtain ⟨U,u,V,v,sub⟩ := mem_nhds_prod_iff.mp (mem_interior_iff_mem_nhds.mp h)
    obtain ⟨O,uo,op,f⟩ := mem_nhds_iff.mp u
    obtain ⟨P,vp,pp,g⟩ := mem_nhds_iff.mp v
    obtain ⟨a,ap,closF⟩ := (isOpen_iff_GPS_gauge O).mp op F f
    obtain ⟨b,bp,closG⟩ := (isOpen_iff_GPS_gauge P).mp pp G g
    refine ⟨min a b,lt_min ap bp,fun A B ha hb=>?_⟩
    apply (order_iff_each_crossing_contains A B).mp
    exact sub (show (A,B) ∈ U ×ˢ V from ⟨uo (closF A (ha.trans_le (min_le_left _ _))),vp (closG B (hb.trans_le (min_le_right _ _)))⟩)
  · rintro ⟨r,p,near⟩
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset ((isOpen_within F r).prod (isOpen_within G r) |>.mem_nhds (Set.mk_mem_prod (within_refl _ p) (within_refl _ p)))
    rintro ⟨A,B⟩ ⟨a,b⟩
    exact (order_iff_each_crossing_contains _ _).mpr (near A B ((within_iff_gauge_lt _ _ _).mp a) ((within_iff_gauge_lt _ _ _).mp b))
#print axioms order_iff_each_crossing_contains
#print axioms strict_iff_all_nearby_crossings
end KiwiLean.R404.GPSBoundary
