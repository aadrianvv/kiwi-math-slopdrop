import KiwiLean.R404.Dec23GPSLocalTilePath

/-! Literal centers as endpoints, rather than fictitious exact contacts with
a Jordan side. A site path whose complete closed tiles fit in the frame and
whose actual centers reach side neighborhoods gives the true almost crossing. -/
noncomputable section
open Real Set Metric Relation
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSLocal GPSQuad

def sideGate (R a:ℝ) (Q:Quad Plane) (b:Bool):Set Site:=scaled R ⁻¹' thickening a (side Q b)

theorem true_tile_gate {R a:ℝ} (rp:0<R) (margin:(2/3:ℝ)/R<a) (Q:Quad Plane) (b:Bool):
    endTiles R Q b⊆sideGate R a Q b:=by
  rintro i ⟨x,yes,mem⟩
  apply mem_thickening_iff.mpr ⟨x,yes,?_⟩
  rw [dist_comm];have H:=dist_to_equilateralVoronoi_center_le rp mem
  rw [div_eq_mul_inv] at margin
  exact H.trans_lt margin

theorem centers_to_almost {R r τ:ℝ} (rp:0<R) (margin:τ≤r) (Q:Quad Plane) (w:Config)
    {x y:Site} (X:x∈sideGate R τ Q false) (Y:y∈sideGate R τ Q true)
    (walk:Walk (openSites w∩frame R r Q) x y):almostCrossed (region R w) r Q:=by
  let D:=openSites w∩frame R r Q
  let H:=thickening r (rectangle Q)∩region R w
  have included {i:Site} (win:i∈D):tile R i⊆H:=fun z h=>⟨win.2 h,mem_iUnion₂.mpr ⟨i,win.1,h⟩⟩
  have arm {i:Site} (win:i∈D) {z:Plane} (zi:z∈tile R i):JoinedIn H (scaled R i) z:=
    (JoinedIn.of_segment_subset (tile_star R i zi)).mono (included win)
  have joined {i j:Site} (W:Walk D i j):JoinedIn H (scaled R i) (scaled R j):=by
    obtain ⟨start,path⟩:=W
    induction path with
    | refl=>exact JoinedIn.refl (included start (center_mem_tile _ _))
    | @tail j k prev step ih=>
      have mj:=(show Walk D i j from ⟨start,prev⟩).target_mem
      obtain ⟨p,hj,hk⟩:=meeting_of_adjacent rp step.1
      exact ih.trans ((arm mj hj).trans (arm step.2 hk).symm)
  obtain ⟨p,hp⟩:=joined walk
  refine ⟨Set.range p,isCompact_range p.continuous,isPreconnected_range p.continuous,Set.range_subset_iff.mpr hp,
    ⟨scaled R x,⟨0,p.source⟩,?_⟩,⟨scaled R y,⟨1,p.target⟩,?_⟩⟩
  · obtain ⟨z,hz,d⟩:=mem_thickening_iff.mp X;exact mem_thickening_iff.mpr ⟨z,hz,d.trans_le margin⟩
  · obtain ⟨z,hz,d⟩:=mem_thickening_iff.mp Y;exact mem_thickening_iff.mpr ⟨z,hz,d.trans_le margin⟩

#print axioms true_tile_gate
#print axioms centers_to_almost
end KiwiLean.R404.Triangular.GPSPlane
