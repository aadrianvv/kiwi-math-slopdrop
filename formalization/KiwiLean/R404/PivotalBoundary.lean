import KiwiLean.R404.PivotalSquareHex

/-! # Open boundary contacts give crossing labels

Move along a shared side to its midpoint. Every point after the start
has exactly two closest centers, hence this motion misses the marked
corners. The exposed midpoint stays in the same angular interval. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem edge_only_corner {x y : Site} (e : adjacent x y) {z w : ℂ} (hit : z ∈ tile x)
    (seg : w ∈ segment ℝ z (middle x y)) (corner : Corner w) : w = z := by
  obtain ⟨q,hx,hy,hq⟩ := corner x y
  obtain ⟨a,b,ap,bp,eq,rfl⟩ := seg
  rcases bp.eq_or_lt with be|pos
  · rw [← be,zero_smul,add_zero,show a = 1 by linarith,one_smul]
  have lt : dist (middle x y) (center x) < dist (middle x y) (center q) := by
    linarith only [middle_half e,third_far e hx hy]
  have le := mul_nonpos_of_nonneg_of_nonpos ap
    (sub_nonpos.mpr (pow_le_pow_left₀ dist_nonneg (hit q) 2))
  have neg := mul_neg_of_pos_of_neg pos
    (sub_neg.mpr ((sq_lt_sq₀ dist_nonneg dist_nonneg).mpr lt))
  have cmp := sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hq x) 2)
  rw [affine_distances _ _ _ _ a b eq] at cmp
  exact False.elim (cmp.not_gt (add_neg_of_nonpos_of_neg le neg))

variable {V A : Set Site} {D : Pointed V} {x : Site}

theorem side_capture {t a b : ℝ} (oa : 0 ≤ a) (bt : b < 2*π) (h : t ∈ Ioo a b)
    (tip : Corner (D.edge 0)) (ca : Corner (D.edge a)) (cb : Corner (D.edge b))
    (inside : x ∈ V) (hit : D.edge t ∈ tile x) :
    ∃ y, Exposed V x y ∧ D.offset (middle x y) ∈ Ioo a b := by
  have border := D.edge_mem t
  rw [frontier_tiles] at border
  obtain ⟨y,hy,other⟩ := mem_union.mp border.2
  have e := (touching hit other).resolve_left (fun eq => hy (eq ▸ inside))
  refine ⟨y,⟨inside,hy,e⟩,?_⟩
  let K := segment ℝ (D.edge t) (middle x y)
  have first : D.edge t ∈ K := left_mem_segment _ _ _
  have last : middle x y ∈ K := right_mem_segment _ _ _
  have sub : K ⊆ frontier (tileRegion V) := by
    apply Subset.trans _ (edge_sub inside hy)
    exact ((tile_convex _).inter (tile_convex _)).segment_subset ⟨hit,other⟩
      ⟨middle_tile e,by rw [middle_swap];exact middle_tile (adjacent_symm e)⟩
  have avoid {u : ℝ} (range : u ∈ Icc 0 b) (cut : Corner (D.edge u)) (ne : u ≠ t) :
      D.edge u ∉ K := fun mem => ne (D.edge_inj (a := 0) (by linarith only [bt])
    range ⟨oa.trans h.1.le,h.2.le⟩ (edge_only_corner e hit mem cut))
  have cont := D.offset_cont sub (avoid ⟨le_rfl,by linarith only [h.1,h.2,oa]⟩ tip
    (ne_of_lt (oa.trans_lt h.1)))
  have off : D.offset (D.edge t) = t := D.offset_edge ⟨oa.trans_lt h.1,h.2.le.trans bt.le⟩
  have conn : IsPreconnected K := (convex_segment _ _).isPreconnected
  constructor
  · by_contra! low
    obtain ⟨z,hz,eq⟩ := conn.intermediate_value last first cont
      (show a ∈ Icc _ _ from ⟨low,by rw [off];exact h.1.le⟩)
    apply avoid ⟨oa,h.1.le.trans h.2.le⟩ ca h.1.ne
    rwa [← eq,D.edge_offset (sub hz)]
  by_contra! high
  obtain ⟨z,hz,eq⟩ := conn.intermediate_value first last cont
    (show b ∈ Icc _ _ from ⟨by rw [off];exact h.2.le,high⟩)
  apply avoid ⟨by linarith only [h.1,h.2,oa],le_rfl⟩ cb h.2.ne'
  rwa [← eq,D.edge_offset (sub hz)]

theorem trimmed_cross {z : Triple} {η : ℝ} (dom : Domain V)
    (tip : Corner (D.edge 0)) (tag : Tagged D z) (hp : 0 < η) {ω : Config}
    (cross : straddles D (openSites ω ∩ V) η (z 0-η) (z 1+η) (z 2-η)) :
    ω ∈ (D.quad dom z).event := by
  obtain ⟨x,y,path,⟨s,hs,left⟩,⟨t,ht,right⟩⟩ := cross
  have sa : s ∈ Ioo 0 (z 0) := by constructor <;> linarith only [hp,hs.1,hs.2]
  have tb : t ∈ Ioo (z 1) (z 2) := by constructor <;> linarith only [hp,ht.1,ht.2]
  obtain ⟨i,e,u⟩ := side_capture le_rfl (tag.range 0).2 sa tip tip (tag.corner 0) path.1.2 left
  obtain ⟨j,f,v⟩ := side_capture (tag.range 1).1.le (tag.range 2).2 tb tip
    (tag.corner 1) (tag.corner 2) path.target_mem.2 right
  exact ⟨x,⟨i,e,u.2⟩,y,⟨j,f,v⟩,path⟩

#print axioms trimmed_cross
end KiwiLean.R404.Triangular.PivotalAngle
