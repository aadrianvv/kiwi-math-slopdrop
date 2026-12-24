import KiwiLean.R404.PivotalChannel
import KiwiLean.R398.PeelMidTransport
import KiwiLean.R404.TriangularArmTranslation

/-! # Discretizing a chart channel

Control of the chart mesh on every closed tile transfers the
half-plane and boundary conditions to literal lattice walks. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem gather {T : Set Site} {G : Set ℂ} (conn : IsPreconnected G)
    (cover : G ⊆ unionTiles T) {x y : Site} (hx : x ∈ T) (hy : y ∈ T)
    (a : (G ∩ tile x).Nonempty) (b : (G ∩ tile y).Nonempty) : Walk T x y := by
  let A := {i | Walk T x i}
  by_contra no
  have sub : G ⊆ unionTiles A ∪ unionTiles (T \ A) := by
    intro z hz
    obtain ⟨i,hi,hit⟩ := mem_union.mp (cover hz)
    by_cases h : i ∈ A
    · exact Or.inl (mem_union.mpr ⟨i,h,hit⟩)
    exact Or.inr (mem_union.mpr ⟨i,⟨hi,h⟩,hit⟩)
  obtain ⟨p,hp,tp⟩ := a
  obtain ⟨q,hq,tq⟩ := b
  obtain ⟨_,_,u,v⟩ := isPreconnected_closed_iff.mp conn _ _ (closed_all A) (closed_all (T \ A))
    sub ⟨p,hp,mem_union.mpr ⟨x,Walk.refl hx,tp⟩⟩ ⟨q,hq,mem_union.mpr ⟨y,⟨hy,no⟩,tq⟩⟩
  obtain ⟨i,hi,ti⟩ := mem_union.mp u
  obtain ⟨j,⟨hj,off⟩,tj⟩ := mem_union.mp v
  apply off
  rcases touching ti tj with eq|e
  · exact eq ▸ hi
  exact Walk.tail hi e hj

variable {V : Set Site} (D : DiskMap V)

theorem exposed_unit {x y : Site} (e : Exposed V x y) :
    ‖D.project (middle x y)‖ = 1 := by
  have bound := D.project_closure e.mem.1
  rw [mem_closedBall,dist_zero_right] at bound
  exact bound.antisymm (le_of_not_gt fun low => e.mem.2 (interior_maximal
    (Subset.refl (tileRegion V)) isOpen_interior (D.inside e.mem.1 low)))

def track (d b : ℂ) (h M : ℝ) (v : Site) : Set Site :=
  {x | x ∈ V ∧ ‖center x‖ ≤ 2*accessBound M h+1 ∧ 0 < along d (D.project (center x)) ∧
    (h/2 ≤ along d (D.project (center x)) ∨ ∃ n : ℕ, 1 ≤ n ∧ x = n • v) ∧
    ∀ y, Exposed V x y → dist (D.project (middle x y)) b ≤ 2*h}

variable {D} {d b : ℂ} {h M : ℝ} {v x : Site}

theorem track_channel (hp : 0 < h) (mesh : D.Mesh (h/16)) (du : ‖d‖ = 1)
    {z : ℂ} (good : Controlled D d b h M z) (hx : x ∈ V) (tileHit : D.map z ∈ tile x) :
    x ∈ track D d b h M v := by
  have inside : z ∈ closedBall (0:ℂ) 1 := by rw [mem_closedBall,dist_zero_right];exact good.inside
  have near (w : ℂ) (hw : w ∈ tile x) : dist z (D.project w) ≤ h/16 := by
    simpa only [D.left inside] using mesh x hx _ tileHit w hw
  have side : h/2 ≤ along d (D.project (center x)) := by
    linarith only [good.side,along_dist du z (D.project (center x)),near _ (center_tile x),hp]
  refine ⟨hx,?_,by linarith only [side,hp],Or.inl side,?_⟩
  · have cmp := dist_triangle (center x) (D.map z) 0
    rw [dist_zero_right,dist_zero_right,dist_comm (center x)] at cmp
    linarith only [cmp,tile_distance tileHit,good.size]
  intro y e
  have close := near _ (middle_tile e.adj)
  rw [dist_comm] at close
  have s := dist_triangle (D.project (middle x y)) z 0
  rw [dist_zero_right,exposed_unit D e,dist_zero_right] at s
  exact (dist_triangle _ z _).trans (by linarith only [s,good.target,close,hp])

theorem track_extension (hp : 0 < h) (mesh : D.Mesh (h/16)) (du : ‖d‖ = 1)
    (start : x ∈ track D d b h M v)
    {K : Set ℂ} (conn : IsPreconnected K) (first : D.project (center x) ∈ K)
    (last : ∃ z ∈ K, ‖z‖ = 1) (ok : ∀ z ∈ K, Controlled D d b h M z) :
    ∃ i j : Site, Exposed V i j ∧ Walk (track D d b h M v) x i := by
  have sub : K ⊆ closedBall (0:ℂ) 1 := fun z hz => by
    rw [mem_closedBall,dist_zero_right];exact (ok _ hz).inside
  have c := D.regular.2
  rw [closure_ball _ one_ne_zero] at c
  have connected := conn.image _ (c.mono sub)
  have pick (z : ℂ) (hz : z ∈ K) : ∃ i ∈ track D d b h M v, D.map z ∈ tile i := by
    have mem := D.map_closure (sub hz)
    rw [closure_tiles] at mem
    obtain ⟨i,hi,hit⟩ := mem_union.mp mem
    exact ⟨i,track_channel hp mesh du (ok _ hz) hi hit,hit⟩
  have cover : D.map '' K ⊆ unionTiles (track D d b h M v) := by
    rintro _ ⟨z,hz,rfl⟩
    exact mem_union.mpr (pick z hz)
  obtain ⟨z,hz,u⟩ := last
  obtain ⟨i,hi,hit⟩ := pick z hz
  have out : D.map z ∈ (tileRegion V)ᶜ := D.boundary u
  rw [outside_tiles] at out
  obtain ⟨j,hj,t⟩ := mem_union.mp out
  have adj := (touching hit t).resolve_left (fun eq => hj (eq ▸ hi.1))
  refine ⟨i,j,⟨hi.1,hj,adj⟩,gather connected cover start hi ?_ ⟨_,mem_image_of_mem _ hz,hit⟩⟩
  exact ⟨center x,⟨_,first,D.right (tile_subset_closure start.1 (center_tile x))⟩,center_tile x⟩

#print axioms track_extension
end KiwiLean.R404.Triangular.PivotalAngle
