import KiwiLean.R404.Dec23GPSLocalTilePath
import KiwiLean.R404.TriangularRectangleWalkDrawing
import KiwiLean.R404.TriangularSpatialRounding
/-! Genuine polygonal centerlines: physical compact crossings have a path
in the drawing of same-color occupied sites in a narrow enlarged room.
The two color drawings are disjoint, unlike the unions of CLOSED tiles. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter Real Metric GPSQuad
open scoped ENNReal Topology

def drawMap (R:ℝ)(z:ℝ×ℝ):Plane:=R⁻¹ • equilateralCoordinates z
def drawRoom (R:ℝ)(U:Set Site):Set Plane:=drawMap R '' rectangularWalkDrawing U
theorem drawMap_continuous (R:ℝ):Continuous (drawMap R):=by
  unfold drawMap
  exact (continuous_const (y:=(R⁻¹:ℝ))).smul continuous_equilateralCoordinates
theorem drawMap_site (R:ℝ)(x:Site):drawMap R (sitePoint x)=scaled R x:=
  congrArg (fun z:Plane=>R⁻¹ • z) (equilateralCoordinates_lattice x)
theorem drawMap_injective {R:ℝ}(rp:0<R):Function.Injective (drawMap R):=by
  intro x y eq
  apply equilateralCoordinates_injective
  have E:=congrArg (fun z:Plane=>R • z) eq
  simpa only [drawMap,smul_smul,mul_inv_cancel₀ rp.ne',one_smul] using E

theorem drawn_disjoint {R:ℝ}(rp:0<R){U V:Set Site}(uv:Disjoint U V):Disjoint (drawRoom R U) (drawRoom R V):=by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  exact disjoint_left.mp (rectangularWalkDrawing_disjoint uv) hx (drawMap_injective rp eq ▸ hy)

theorem drawMap_edge (R:ℝ)(x y:Site)(s:ℝ):
    drawMap R (edgePoint x y s)=scaled R x+s • (scaled R y-scaled R x):=by
  ext j
  fin_cases j <;> simp [drawMap,edgePoint,equilateralCoordinates,scaled,equilateral,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply] <;> ring

theorem drawRoom_mono (R:ℝ){U V:Set Site}(uv:U⊆V):drawRoom R U⊆drawRoom R V:=by
  apply image_mono
  rintro z (h|h)
  · exact Or.inl (image_mono uv h)
  · obtain ⟨e,he⟩:=mem_iUnion.mp h
    exact Or.inr (mem_iUnion.mpr ⟨⟨e.val,e.prop.1,uv e.prop.2.1,uv e.prop.2.2⟩,he⟩)

theorem drawing_in_tiles {R:ℝ}(rp:0<R)(U:Set Site):drawRoom R U⊆⋃i∈U,tile R i:=by
  rintro z ⟨v,hv,rfl⟩
  rcases hv with a|b
  · obtain ⟨i,hi,rfl⟩:=a
    exact mem_iUnion₂.mpr ⟨i,hi,drawMap_site R i ▸ center_mem_tile R i⟩
  · obtain ⟨e,⟨s,hs,rfl⟩⟩:=mem_iUnion.mp b
    rw [drawMap_edge]
    rcases segment_step_mem_tiles rp e.prop.1 hs.1 hs.2 with z|z
    · exact mem_iUnion₂.mpr ⟨e.val.1,e.prop.2.1,z⟩
    · exact mem_iUnion₂.mpr ⟨e.val.2,e.prop.2.2,z⟩

theorem drawn_tube {R r:ℝ}(rp:0<R)(fine:(4/3:ℝ)/R<r)(Q:Quad Plane)(w:Config)
    (yes:crossed (region R w) Q):∃x y:Plane, x∈thickening r (side Q false) ∧ y∈thickening r (side Q true) ∧
    ∃P:Path x y,∀t,P t∈drawRoom R (openSites w) ∩ thickening r (rectangle Q):=by
  obtain ⟨i,⟨a,ma,ia⟩,j,⟨b,mb,jb⟩,W⟩:=discrete_of_crossed rp fine Q w yes
  have near {k:Site}{u:Plane}(mem:u∈tile R k):dist (scaled R k) u<r:=by
    rw [dist_comm];have H:=dist_to_equilateralVoronoi_center_le rp mem
    have d:(2/3:ℝ)/R≤(4/3:ℝ)/R:=div_le_div_of_nonneg_right (by norm_num) rp.le
    rw [div_eq_mul_inv] at d fine
    exact H.trans_lt (d.trans_lt fine)
  refine ⟨scaled R i,scaled R j,mem_thickening_iff.mpr ⟨a,ma,near ia⟩,mem_thickening_iff.mpr ⟨b,mb,near jb⟩,?_⟩
  obtain ⟨P,hP⟩:=W.joinedIn_drawing
  rw [←drawMap_site R i,←drawMap_site R j]
  refine ⟨P.map (drawMap_continuous R),?_⟩
  intro t
  have h:drawMap R (P t)∈drawRoom R (openSites w∩frame R r Q):=mem_image_of_mem _ (hP t)
  obtain ⟨k,hk,loc⟩:=mem_iUnion₂.mp (drawing_in_tiles rp _ h)
  exact ⟨drawRoom_mono R inter_subset_left h,hk.2 loc⟩
#print axioms drawn_disjoint
#print axioms drawn_tube
end KiwiLean.R404.Triangular.GPSPlane