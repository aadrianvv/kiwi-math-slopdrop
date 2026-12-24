import KiwiLean.R404.Dec23GPSLocalTileFacts
import KiwiLean.R404.Dec23GPSPhysicalGuardMetric
import KiwiLean.R404.Dec23GPSLocalCollar
import KiwiLean.R404.Dec23GPSLocalPivotArms

/-! Equivalence, up to the provably available geometric buffer, of true
Voronoi compact crossings and finite site-walk connections. A successful
walk can be converted back to a compact connected colored witness, keeping
the original marked sides and the full physical tube restriction. -/
noncomputable section
open Real Set TopologicalSpace Filter Metric MeasureTheory Function
open scoped Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSQuad GPSLocal
theorem region_walk
    {R : ℝ} (hR : 0 < R) {ω : Config} {K : Set Plane}
    (hK : IsCompact K) (hConst : IsPreconnected K) (hCover : K ⊆ region R ω)
    {x y : Site} (hx : x ∈ openSites ω) (hy : y ∈ openSites ω)
    (hxK : (K ∩ tile R x).Nonempty)
    (hyK : (K ∩ tile R y).Nonempty) :
    Walk (openSites ω) x y := by
  classical
  by_contra hn
  let L : Set Site := {z | (K ∩ tile R z).Nonempty}
  have hFin : L.Finite := (exact_local_tiles hR).finite K hK
  let A : Set Site := {z ∈ L | Walk (openSites ω) x z}
  let B : Set Site := {z ∈ L | z ∈ openSites ω ∧ ¬Walk (openSites ω) x z}
  let V₁ := ⋃ z ∈ A, tile R z
  let V₂ := ⋃ z ∈ B, tile R z
  have hV₁ : IsClosed V₁ := (hFin.subset (show A ⊆ L from fun _ h => h.1)).isClosed_biUnion
    (fun z _ => isClosed_tile R z)
  have hV₂ : IsClosed V₂ := (hFin.subset (show B ⊆ L from fun _ h => h.1)).isClosed_biUnion
    (fun z _ => isClosed_tile R z)
  have hSub : K ⊆ V₁ ∪ V₂ := by
    intro u hu
    obtain ⟨z,hz,huz⟩ := mem_iUnion₂.mp (hCover hu)
    have hL : z ∈ L := ⟨u,hu,huz⟩
    by_cases hz' : Walk (openSites ω) x z
    · exact Or.inl (mem_iUnion₂.mpr ⟨z,⟨hL,hz'⟩,huz⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨z,⟨hL,hz,hz'⟩,huz⟩)
  have hN₁ : (K ∩ V₁).Nonempty := by
    obtain ⟨u,hu,hux⟩ := hxK
    exact ⟨u,hu,mem_iUnion₂.mpr ⟨x,⟨⟨u,hu,hux⟩,Walk.refl hx⟩,hux⟩⟩
  have hN₂ : (K ∩ V₂).Nonempty := by
    obtain ⟨u,hu,huy⟩ := hyK
    exact ⟨u,hu,mem_iUnion₂.mpr ⟨y,⟨⟨u,hu,huy⟩,hy,hn⟩,huy⟩⟩
  obtain ⟨u,_,hu₁,hu₂⟩ := isPreconnected_closed_iff.1 hConst _ _ hV₁ hV₂ hSub hN₁ hN₂
  obtain ⟨i,hi,hui⟩ := mem_iUnion₂.mp hu₁
  obtain ⟨j,hj,huj⟩ := mem_iUnion₂.mp hu₂
  have hi' : Walk (openSites ω) x i := hi.2
  have hj' : ¬Walk (openSites ω) x j := hj.2.2
  have hDiff : i ≠ j := by
    rintro rfl
    exact hj' hi'
  exact hj' (hi'.tail (adjacent_of_tiles_intersection hR hDiff hui huj) hj.2.1)


def frame (R r : ℝ) (Q : Quad Plane) : Set Site := {i | tile R i ⊆ thickening r (rectangle Q)}
def endTiles (R : ℝ) (Q : Quad Plane) (b : Bool) : Set Site := {i | (side Q b ∩ tile R i).Nonempty}
def tubeEvent (R r : ℝ) (Q : Quad Plane) : Set Config :=
  {w | connects (frame R r Q) (endTiles R Q false) (endTiles R Q true) w}

theorem cell_span {R : ℝ} (rp : 0<R) {i j : Site} {z p : Plane} (zj : z∈tile R j) (pi : p∈tile R i) :
    dist z p ≤ (4/3 + 2*(latticeDist i j:ℝ))/R := by
  have H := dist_triangle z (scaled R j) p
  have K := dist_triangle (scaled R j) (scaled R i) p
  have J := dist_to_equilateralVoronoi_center_le rp zj
  have I := dist_to_equilateralVoronoi_center_le rp pi
  have E := euclideanRadius_le_two_siteRadius (j-i)
  have D : dist (scaled R j) (scaled R i) ≤ 2*(latticeDist i j:ℝ)/R := by
    rw [dist_scaled_eq rp]
    exact div_le_div_of_nonneg_right E rp.le
  rw [dist_comm (scaled R i) p] at K
  rw [add_div,div_eq_mul_inv (4/3:ℝ)]
  linarith only [H,K,J,I,D]

theorem discrete_of_crossed {R r : ℝ} (rp : 0<R) (fine : (4/3:ℝ)/R<r) (Q : Quad Plane)
    (w : Config) (c : crossed (region R w) Q) : w∈tubeEvent R r Q := by
  obtain ⟨K,C,N,covered,⟨a,ak,al⟩,b,bk,br⟩ := c
  let v : Config := fun i => w i && decide (i∈frame R r Q)
  have eligible (z : K) {i : Site} (zi : z.val ∈ tile R i) : i∈frame R r Q := by
    intro m hm
    apply mem_thickening_iff.mpr ⟨z.val,(covered z.prop).1,?_⟩
    have D : dist m z.val ≤ (4/3:ℝ)/R := by simpa only [latticeDist_self,Nat.cast_zero,mul_zero,add_zero] using cell_span rp hm zi
    exact D.trans_lt fine
  have cov : K ⊆ region R v := by
    intro z zk
    obtain ⟨i,op,zt⟩ := mem_iUnion₂.mp (covered zk).2
    exact mem_iUnion₂.mpr ⟨i,by simp [v,openSites,eligible ⟨z,zk⟩ zt,show w i=true from op],zt⟩
  obtain ⟨x,xt,xa⟩ := mem_iUnion₂.mp (cov ak)
  obtain ⟨y,yt,yb⟩ := mem_iUnion₂.mp (cov bk)
  have W := region_walk rp C N cov xt yt ⟨a,ak,xa⟩ ⟨b,bk,yb⟩
  refine ⟨x,⟨a,al,xa⟩,y,⟨b,br,yb⟩,W.mono ?_⟩
  intro i hi
  change w i=true ∧ i∈frame R r Q
  simpa only [openSites,mem_ofPred_eq,v,Bool.and_eq_true,decide_eq_true_eq] using hi

theorem tube_of_discrete {R r : ℝ} (rp : 0<R) (Q : Quad Plane) (w : Config)
    (yes : w∈tubeEvent R r Q) : tubeCrossed (region R w) r Q := by
  obtain ⟨x,⟨a,al,ax⟩,y,⟨b,br,by'⟩,W⟩ := yes
  let D := openSites w ∩ frame R r Q
  let H := thickening r (rectangle Q) ∩ region R w
  have included {i : Site} (win : i∈D) : tile R i ⊆ H :=
    fun z hz => ⟨win.2 hz,mem_iUnion₂.mpr ⟨i,win.1,hz⟩⟩
  have join {i : Site} (win : i∈D) {z : Plane} (zi : z∈tile R i) : JoinedIn H (scaled R i) z :=
    (JoinedIn.of_segment_subset (tile_star R i zi)).mono (included win)
  have chain {i j : Site} (W': Walk D i j) : JoinedIn H (scaled R i) (scaled R j) := by
    obtain ⟨src,steps⟩ := W'
    induction steps with
    | refl => exact JoinedIn.refl (included src (center_mem_tile _ _))
    | @tail j k prev step ih =>
      have memj := (show Walk D i j from ⟨src,prev⟩).target_mem
      obtain ⟨m,mj,mk⟩ := meeting_of_adjacent rp step.1
      exact ih.trans ((join memj mj).trans (join step.2 mk).symm)
  obtain ⟨p,hp⟩ := (join W.1 ax).symm.trans ((chain W).trans (join W.target_mem by'))
  refine ⟨Set.range p,isCompact_range p.continuous,isPreconnected_range p.continuous,
    Set.range_subset_iff.mpr hp,⟨a,⟨0,p.source⟩,al⟩,b,⟨1,p.target⟩,br⟩

#print axioms discrete_of_crossed
#print axioms tube_of_discrete
end KiwiLean.R404.Triangular.GPSPlane
