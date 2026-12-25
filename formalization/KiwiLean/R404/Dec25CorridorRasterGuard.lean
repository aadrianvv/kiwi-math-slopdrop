import KiwiLean.R404.Dec23GPSLocalTilePath
import KiwiLean.R404.Dec25CorridorPixelCover
import KiwiLean.R404.Dec25CorridorPhysicalAxes
import KiwiLean.R404.RingWiredExterior

/-! Rasterize an arbitrary compact charted quadrilateral only *between
two strict paddings*. Each test now uses ordinary triangular connectivity
inside a finite union of straight axial rectangles and two such terminal
sets; it works for every coloring, including all deterministic paints.
The ambient Jordan sides may have positive area or no finite length. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter Function Metric GPSQuad GPSRoom RimRead GPSLocal
open scoped Topology Classical

private theorem raster_chain {R:ℝ} (rp:0<R) {W:Set Site} {U:Set Plane}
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

def pixelSites (F:Finset Pixel)(R:ℝ) : Set Site :=
  scaled R ⁻¹' pixelUnion nativeAxes F

theorem raster_guard {q Q:Quad Plane} (separate:Robust q Q) :
    ∃ D L H:Finset Pixel,∃κ:ℝ,0<κ ∧ ∀ {R:ℝ},0<R → (4/3:ℝ)/R<κ → ∀ w:Config,
      (crossed (region R w) Q → across (openSites w∩pixelSites D R) (pixelSites L R) (pixelSites H R)) ∧
      (across (openSites w∩pixelSites D R) (pixelSites L R) (pixelSites H R) → crossed (region R w) q) := by
  obtain ⟨r,rp',ctl⟩:=separate.almost_controls
  have cr:IsCompact (rectangle Q):=coe_rectK Q ▸ (rectK Q).isCompact
  have cs(b:Bool):IsCompact (side Q b):=coe_sideK Q b ▸ (sideK Q b).isCompact
  obtain ⟨D,d,dp,_,dm,ds⟩:=compact_pixel_buffer nativeAxes cr rp'
  obtain ⟨L,l,lp,_,lm,ls⟩:=compact_pixel_buffer nativeAxes (cs false) rp'
  obtain ⟨H,h,hp,_,hm,hs⟩:=compact_pixel_buffer nativeAxes (cs true) rp'
  let κ:=min d (min l h)
  have kd:κ≤d:=min_le_left ..
  have kl:κ≤l:=(min_le_right ..).trans (min_le_left ..)
  have kh:κ≤h:=(min_le_right ..).trans (min_le_right ..)
  refine ⟨D,L,H,κ,lt_min dp (lt_min lp hp),?_⟩
  intro R rp fine w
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
    have join:=raster_chain (U:=U) rp (W:=openSites w∩pixelSites D R) (fun i wi z zi=>
      ⟨ds (mem_thickening_iff.mpr ⟨scaled R i,wi.2,(close zi).trans_le kd⟩),mem_iUnion₂.mpr ⟨i,wi.1,zi⟩⟩) W
    obtain ⟨p,inside⟩:=join
    apply ctl _ 
    exact ⟨Set.range p,isCompact_range p.continuous,isPreconnected_range p.continuous,
      Set.range_subset_iff.mpr inside,
      ⟨scaled R x,⟨0,p.source⟩,ls (self_subset_thickening lp _ xl)⟩,
      ⟨scaled R y,⟨1,p.target⟩,hs (self_subset_thickening hp _ yh)⟩⟩

#print axioms raster_guard
end KiwiLean.R404.Triangular.GPSPlane
end

