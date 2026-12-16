import KiwiLean.R398.CardyCoreChart

/-!
# Genuine interior and boundary mid-edges near the comparison points

Every evaluation has a neighboring interior mid-edge on the same
hexagon. Even at an endpoint of a side we can choose a boundary
midpoint of that open side within the angular shrinkage scale.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

variable {V : Set Site} {z : Triple} {D : Pointed V} {ξ : ℝ}

def InteriorMid (V : Set Site) (u : ℂ) : Prop :=
  ∃ x ∈ V, ∃ y ∈ V, adjacent x y ∧ u = middle x y

def AtTile (V : Set Site) (w u : ℂ) : Prop :=
  ∃ x ∈ V, w ∈ tile x ∧ ∃ y ∈ V, adjacent x y ∧ u = middle x y

def OpenArc (z : Triple) (i : ℕ) (t : ℝ) : Prop :=
  (i = 1 ∧ t ∈ Ioo (0:ℝ) (z 0)) ∨ (i = 2 ∧ t ∈ Ioo (z 0) (z 1)) ∨
    (i = 0 ∧ t ∈ Ioo (z 1) (2*π))

theorem AtTile.mid {w u : ℂ} (e : AtTile V w u) : InteriorMid V u := by
  obtain ⟨x,hx,_,y,hy,a,eq⟩ := e
  exact ⟨x,hx,y,hy,a,eq⟩

theorem AtTile.mesh {w u : ℂ} (e : AtTile V w u) (D : Pointed V)
    (q : Budget ξ (radius V)) :
    dist (D.relative u) (D.relative w) ≤ shrinkage ξ (radius V)/100 := by
  obtain ⟨x,hx,hit,y,_,a,rfl⟩ := e
  rw [D.relative_dist]
  exact (D.toDiskMap.power_mesh x hx _ (middle_tile a) _ hit).trans q.fine

theorem adjacent_tile (x : Site) : ∃ y, adjacent x y := by
  refine ⟨(x.1+1,x.2),?_⟩
  simp [adjacent]

theorem zone_tile (D : Pointed V) (q : Budget ξ (radius V)) {w : ℂ} (hw : w ∈ zone D ξ) :
    ∃ u, AtTile V w u := by
  obtain ⟨x,hx,hit⟩ := mem_union.mp (show w ∈ unionTiles V from interior_subset hw.1)
  obtain ⟨y,e⟩ := adjacent_tile x
  have cmp := dist_triangle (center y) (center x) w
  rw [unit_distance (adjacent_symm e),dist_comm (center x) w] at cmp
  have inside : center y ∈ tileRegion V :=
    clearance_ball V w (mem_ball.mpr (by
      linarith only [cmp,tile_bound hit,zone_lower D q hw,q.sample_large,q.sample_small]))
  have hy : y ∈ V := by
    by_contra off
    exact tile_outside off (center_tile y) inside
  exact ⟨middle x y,x,hx,hit,y,hy,e,rfl⟩

theorem zone_mesh (D : Pointed V) (q : Budget ξ (radius V)) :
    D.Mesh (shrinkage ξ (radius V)/100) :=
  fun x hx _ hu _ hv => (D.toDiskMap.power_mesh x hx _ hu _ hv).trans q.fine

theorem nearer_open {δ l t u : ℝ} (mesh : D.Mesh (δ/100)) (dp : 0 < δ) (small : δ ≤ 1/10000)
    (space : l + 1/2 ≤ u) (ht : t ∈ Icc l u) :
    ∃ v, Mid D v ∧ v ∈ Ioo l u ∧ |v-t| ≤ δ := by
  let a := max (l+δ/2) (min t (u-δ/2))
  have al : l+δ/2 ≤ a := le_max_left _ _
  have ar : a ≤ u-δ/2 := max_le (by linarith) (min_le_right _ _)
  have dn : t-δ/2 ≤ a := le_max_of_le_right (le_min (by linarith) (by linarith [ht.2]))
  have up : a ≤ t+δ/2 := max_le (by linarith [ht.1])
    ((min_le_left _ _).trans (by linarith))
  obtain ⟨v,e,near⟩ := nearer_mid mesh a
  rw [abs_le] at near
  exact ⟨v,e,⟨by linarith,by linarith⟩,by rw [abs_le];constructor <;> linarith⟩

theorem arc_mid (D : Pointed V) (q : Budget ξ (radius V)) (hz : Wide z)
    {i : ℕ} {t : ℝ} (arc : Arc z i t) :
    ∃ v, Mid D v ∧ OpenArc z i v ∧ |v-t| ≤ shrinkage ξ (radius V) := by
  rcases arc with ⟨rfl,a⟩|⟨rfl,a⟩|⟨rfl,a⟩
  · obtain ⟨v,m,e,h⟩ := nearer_open (zone_mesh D q) q.dp q.shrink_tiny (by rw [zero_add];exact hz.start) a
    exact ⟨v,m,Or.inl ⟨rfl,e⟩,h⟩
  · obtain ⟨v,m,e,h⟩ := nearer_open (zone_mesh D q) q.dp q.shrink_tiny hz.next a
    exact ⟨v,m,Or.inr (Or.inl ⟨rfl,e⟩),h⟩
  · obtain ⟨v,m,e,h⟩ := nearer_open (zone_mesh D q) q.dp q.shrink_tiny hz.sep.finish a
    exact ⟨v,m,Or.inr (Or.inr ⟨rfl,e⟩),h⟩

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
