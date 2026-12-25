import KiwiLean.R404.Dec25CorridorFiniteRaster
import KiwiLean.R404.Dec25CorridorRegularPixels

/-! Regular common rasterization. The adjustable physical inflation of
ALL rectangles may be chosen after any countable old boundary list.
This rules out spurious one-site channels from incompatible roundings
of equal limiting coordinates. It does not impose any boundary regularity
on the target chart, nor any law on its modified lattice sample. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter Function Metric GPSQuad GPSRoom RimRead GPSLocal
open scoped Topology Classical

private theorem buffered_chain {R:ℝ} (rp:0<R) {W:Set Site} {U:Set Plane}
    (incl:∀i∈W,tile R i⊆U) {i j:Site} (w:Walk W i j) :
    JoinedIn U (scaled R i) (scaled R j) := by
  have join {i:Site}(wi:i∈W){z:Plane}(hz:z∈tile R i): JoinedIn U (scaled R i) z :=
    (JoinedIn.of_segment_subset (tile_star R i hz)).mono (incl i wi)
  obtain ⟨src,steps⟩:=w
  induction steps with
  | refl => exact JoinedIn.refl (incl i src (center_mem_tile _ _))
  | @tail j k prev step ih =>
    have jm:=(show Walk W i j from ⟨src,prev⟩).target_mem
    obtain ⟨z,zj,zk⟩:=meeting_of_adjacent rp step.1
    exact ih.trans ((join jm zj).trans (join step.2 zk).symm)


theorem expandable_raster {q Q:Quad Plane} (separate:Robust q Q) :
    ∃D L H:Finset Pixel,(∀ j : Pixel, j ∈ (D ∪ L ∪ H) → 0 < j.2) ∧ ∃κ:ℝ,0<κ ∧ ∀p∈Ioo (1:ℝ) 2,
      ∀{R:ℝ},0<R → (4/3:ℝ)/R<κ → ∀ w:Config,
      (crossed (region R w) Q → (PixelTest.mk (D.image (grow p)) (L.image (grow p)) (H.image (grow p))).read R w) ∧
      ((PixelTest.mk (D.image (grow p)) (L.image (grow p)) (H.image (grow p))).read R w → crossed (region R w) q) := by
  obtain ⟨r,rp',ctl⟩:=separate.almost_controls
  have cr:IsCompact (rectangle Q):=coe_rectK Q ▸ (rectK Q).isCompact
  have cs(b:Bool):IsCompact (side Q b):=coe_sideK Q b ▸ (sideK Q b).isCompact
  obtain ⟨D,d,dp,posD,gD⟩:=expandable_pixels nativeAxes cr rp'
  obtain ⟨L,l,lp,posL,gL⟩:=expandable_pixels nativeAxes (cs false) rp'
  obtain ⟨H,h,hp,posH,gH⟩:=expandable_pixels nativeAxes (cs true) rp'
  let κ:=min d (min l h)
  have kd:κ≤d:=min_le_left ..
  have kl:κ≤l:=(min_le_right ..).trans (min_le_left ..)
  have kh:κ≤h:=(min_le_right ..).trans (min_le_right ..)
  refine ⟨D,L,H,?_,κ,lt_min dp (lt_min lp hp),?_⟩
  · intro j hj
    rcases Finset.mem_union.mp hj with near|hit
    · exact (Finset.mem_union.mp near).elim (posD j) (posL j)
    · exact posH j hit
  intro p hp' R rp fine w
  obtain ⟨dm,ds⟩:=gD p hp'
  obtain ⟨lm,ls⟩:=gL p hp'
  obtain ⟨hm,hs⟩:=gH p hp'
  have close {z:Plane}{i:Site}(zi:z∈tile R i):dist z (scaled R i)<κ := by
    have e:=dist_to_equilateralVoronoi_center_le rp zi
    have C:(2/3:ℝ)/R ≤ (4/3:ℝ)/R :=div_le_div_of_nonneg_right (by norm_num) rp.le
    rw [div_eq_mul_inv] at C
    exact (e.trans C).trans_lt fine
  constructor
  · intro yes
    obtain ⟨x,⟨a,al,ax⟩,y,⟨b,br,by'⟩,W⟩:=discrete_of_crossed rp fine Q w yes
    have cxl : dist (scaled R x) a < l := by rw [dist_comm];exact (close ax).trans_le kl
    have cyh : dist (scaled R y) b < h := by rw [dist_comm];exact (close by').trans_le kh
    refine ⟨x,lm (mem_thickening_iff.mpr ⟨a,al,cxl⟩),
      y,hm (mem_thickening_iff.mpr ⟨b,br,cyh⟩),W.mono ?_⟩
    intro i wi
    exact ⟨wi.1,dm ((thickening_mono kd _) (wi.2 (center_mem_tile _ _)))⟩
  · rintro ⟨x,xl,y,yh,W⟩
    let U:=thickening r (rectangle Q)∩region R w
    have join:=buffered_chain (U:=U) rp (W:=openSites w∩pixelSites (D.image (grow p)) R) (fun i wi z zi=>
      ⟨ds (mem_thickening_iff.mpr ⟨scaled R i,wi.2,(close zi).trans_le kd⟩),mem_iUnion₂.mpr ⟨i,wi.1,zi⟩⟩) W
    obtain ⟨p,inside⟩:=join
    apply ctl _ 
    exact ⟨Set.range p,isCompact_range p.continuous,isPreconnected_range p.continuous,
      Set.range_subset_iff.mpr inside,
      ⟨scaled R x,⟨0,p.source⟩,ls (self_subset_thickening lp _ xl)⟩,
      ⟨scaled R y,⟨1,p.target⟩,hs (self_subset_thickening hp _ yh)⟩⟩


def pixelFacesGeneric (F : Finset Pixel)(p:ℝ)(old:Set ℝ) : Prop :=
  ∀a:Bool,∀i∈F,∀j∈F,
    let x:=fun i:Pixel=>if a then i.1.1 else i.1.2
    x i-p*i.2≠x j+p*j.2 ∧ x i-p*i.2∉old ∧ x i+p*i.2∉old

theorem regular_raster_panel {I:Type*} [Fintype I] (hard easy:I→Quad Plane)
    (sep:∀i,Robust (easy i) (hard i))(old:Set ℝ)(hc:old.Countable)
    (R:ℕ→ℝ)(rp:∀n,0<R n)(large:Tendsto R atTop atTop) :
    ∃D L H:I→Finset Pixel,∃p∈Ioo (1:ℝ) 2,
      pixelFacesGeneric (Finset.univ.biUnion (fun i=>D i∪L i∪H i)) p old ∧
      ∀ᶠ n in atTop, ∀w:Config,
        let test(i:I):= (PixelTest.mk ((D i).image (grow p)) ((L i).image (grow p)) ((H i).image (grow p))).read (R n) w
        ((∀i,crossed (region (R n) w) (hard i)) → ∀i,test i) ∧
        ((∀i,test i) → ∀i,crossed (region (R n) w) (easy i)) := by
  choose D L H radii κ pos proof using fun i=>expandable_raster (sep i)
  let F:=Finset.univ.biUnion (fun i=>D i∪L i∪H i)
  have all(i:↥F):0 < i.val.2:=by
    obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp i.property
    exact radii j i.val hj
  obtain ⟨p,hp,valid⟩:=common_regular_pixels (fun i:↥F=>i.val) all old hc
  refine ⟨D,L,H,p,hp,?_,?_⟩
  · intro b i hi j hj
    exact valid b ⟨i,hi⟩ ⟨j,hj⟩
  · have inv:Tendsto (fun n=>(4/3:ℝ)/R n) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp large).const_mul (4/3:ℝ)
    filter_upwards [Filter.eventually_all.mpr (fun i=>inv.eventually_lt_const (pos i))] with n small w
    exact ⟨fun h i=>(proof i p hp (rp n) (small i) w).1 (h i),
      fun h i=>(proof i p hp (rp n) (small i) w).2 (h i)⟩

#print axioms expandable_raster
#print axioms regular_raster_panel
end KiwiLean.R404.Triangular.GPSPlane
end


