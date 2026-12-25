import KiwiLean.R404.Dec25CorridorHalfEdgeArms
import KiwiLean.R404.Dec25CorridorPhysicalArmDrawings

/-! The four paths start on *actual shared hex faces* of the inner
mask and end on actual shared faces of the exterior; each entire path
is inside the tiles of its own colored annular trace. All four compact
paths have pairwise positive clearance on the very same configuration.
Outside colors are not used, including at the boundary face contacts. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Metric GPSQuad Clock
open scoped Classical Topology

private theorem half_in_tile {a b:Site}{R:ℝ}(rp:0 < R)(ab:adjacent a b){z:Triangular.Plane}(hz:z∈halfEdge a b):
    drawMap R z∈tile R a:=by
  obtain ⟨t,t0,th,rfl⟩:=hz
  apply half_mesh_closedBall_subset_tile rp
  change dist (drawMap R (edgePoint a b t)) (scaled R a)≤R⁻¹/2
  rw [drawMap_edge,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg t0,
    ←dist_eq_norm,dist_scaled_eq rp,GPSPlane.euclideanRadius_sub_of_adjacent ab,one_div]
  linarith only [mul_le_mul_of_nonneg_right th (inv_nonneg.mpr rp.le)]

private theorem midpoint_both {a b:Site}{R:ℝ}(rp:0 < R)(ab:adjacent a b):
    drawMap R (edgePoint a b (1/2))∈tile R a ∩ tile R b:=by
  have rev:edgePoint a b (1/2)=edgePoint b a (1/2):=by
    apply Prod.ext <;> simp only [edgePoint] <;> ring
  exact ⟨half_in_tile rp ab ⟨1/2,by norm_num,le_rfl,rfl⟩,
    half_in_tile rp (adjacent_symm ab) ⟨1/2,by norm_num,le_rfl,rev⟩⟩

private theorem half_join {V F:Set Site}{a b:Site}(h:adjacent a b)(ha:a∈V)(hb:b∈F):
    JoinedIn (halfRoom V F) (sitePoint a) (edgePoint a b (1/2)):=by
  apply JoinedIn.ofLine (f:=fun t:ℝ=>edgePoint a b (t/2)) (by unfold edgePoint; fun_prop)
  · simpa only [zero_div] using edgePoint_zero a b
  · rfl
  rintro z ⟨t,ht,rfl⟩
  exact .inr ⟨a,ha,b,.inr hb,h,t/2,by linarith only [ht.1],by linarith only [ht.2],rfl⟩

/-- Literal inner and outer shared-face midpoint witnesses at every mesh, not merely centers
within one mesh of the boundaries. No assumption that the four surrounding outside sites differ. -/
theorem whole_face_paths {R:ℝ}(rp:0 < R){s:ℕ}{O:Set Site}{u:Config}(A:ContactArms s O u):
    ∃a b:Fin 4→GPSPlane.Plane,∃P:∀i,Path (a i) (b i),
      (∀i,∃x∈boxAround 0 s,adjacent (A.start i) x ∧ a i=drawMap R (edgePoint (A.start i) x (1/2)) ∧ a i∈tile R (A.start i)∩tile R x) ∧
      (∀i,∃x∉O,adjacent (A.stop i) x ∧ b i=drawMap R (edgePoint (A.stop i) x (1/2)) ∧ b i∈tile R (A.stop i)∩tile R x) ∧
      (∀i t,∃z∈(A.path i).support,P i t∈tile R z ∧ z∈O ∧ z∉boxAround 0 s ∧ u z=parityColor A.phase i) ∧
      ∃δ:ℝ,0 < δ ∧ Pairwise (fun i j=>Disjoint (cthickening δ (range (P i))) (cthickening δ (range (P j)))):=by
  choose x inner ex using A.inner
  choose y outer ey using A.outer
  let V:=fun i=>{z:Site|z∈(A.path i).support}
  let F:=boxAround 0 s ∪ Oᶜ
  let ax:=fun i=>edgePoint (A.start i) (x i) (1/2)
  let ay:=fun i=>edgePoint (A.stop i) (y i) (1/2)
  have miss (i:Fin 4):Disjoint (V i) F:=by
    apply disjoint_left.mpr
    intro z vz outside
    obtain ⟨o,h,_⟩:=A.covered i z vz
    exact outside.elim h (fun no=>no o)
  have inplane (i:Fin 4):JoinedIn (halfRoom (V i) F) (ax i) (ay i):=by
    have H:=((path_on_support (A.path i)).joinedIn_drawing).mono (ordinary_drawing_subset (V i) F)
    have l:=half_join (V:=V i) (F:=F) (ex i) (A.path i).start_mem_support (.inl (inner i))
    have r:=half_join (V:=V i) (F:=F) (ey i) (A.path i).end_mem_support (.inr (outer i))
    exact l.symm.trans (H.trans r)
  choose p hp using inplane
  let P i:Path (drawMap R (ax i)) (drawMap R (ay i)):=(p i).map (drawMap_continuous R)
  refine ⟨_,_,P,fun i=>⟨x i,inner i,ex i,rfl,midpoint_both rp (ex i)⟩,
    fun i=>⟨y i,outer i,ey i,rfl,midpoint_both rp (ey i)⟩,?_,?_⟩
  · intro i t
    obtain (⟨z,v,eq⟩|⟨z,v,d,_,adj,w⟩):=(hp i t)
    · refine ⟨z,v,?_,A.covered i z v⟩
      change drawMap R (p i t)∈tile R z
      rw [←eq,drawMap_site]
      exact center_mem_tile R z
    exact ⟨z,v,half_in_tile rp adj w,A.covered i z v⟩
  apply finite_path_tubes _ (fun i=>isCompact_range (P i).continuous)
  intro i j ij
  apply disjoint_left.mpr
  rintro z ⟨t,rfl⟩ ⟨v,e⟩
  have e':p j v=p i t:=drawMap_injective rp e
  exact disjoint_left.mp (face_rooms_disjoint (A.apart ij) (miss i) (miss j)) (hp i t) (e' ▸ hp j v)
#print axioms whole_face_paths
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end


