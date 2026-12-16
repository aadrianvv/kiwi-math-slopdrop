import KiwiLean.R398.PeelCutGround

/-!
# A literal walk crossing a level hits the analytic crosscut

No lattice edge is replaced by a jump in disk coordinates. At each
edge use the two center-to-midpoint spokes. Their union is connected
and entirely inside the open domain, including the shared midpoint.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Crosscut

theorem middle_inside {V : Set Site} {x y : Site} (hx : x ∈ V) (hy : y ∈ V)
    (adj : adjacent x y) : middle x y ∈ tileRegion V := by
  by_contra outside
  have out : middle x y ∈ unionTiles Vᶜ := by rwa [← outside_tiles]
  obtain ⟨q,hq,hit⟩ := mem_union.mp out
  rcases middle_only adj hit with eq|eq
  · exact hq (eq.symm ▸ hx)
  · exact hq (eq.symm ▸ hy)

theorem spoke_in {V : Set Site} {s : Site} (hs : s ∈ V) {z : ℂ}
    (hit : z ∈ tile s) (inside : z ∈ tileRegion V) :
    MapsTo (spoke s z) (Icc 0 1) (tileRegion V) := by
  intro t ht
  rcases ht.2.eq_or_lt with rfl|lt
  · rwa [spoke_one]
  · exact spoke_inside hs hit (show t ∈ Ico 0 1 from ⟨ht.1,lt⟩)
      (mem_ball_self (by linarith only [lt]))

theorem spoke_tile {s : Site} {z : ℂ} (hit : z ∈ tile s) :
    MapsTo (spoke s z) (Icc 0 1) (tile s) := by
  intro t ht
  have eq : spoke s z t = (1-t) • center s + t • z := by
    rw [spoke,Complex.real_smul,Complex.real_smul];push_cast;ring
  rw [eq]
  exact tile_convex _ (center_tile _) hit (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem edge_sweep {V : Set Site} {x y : Site} (hx : x ∈ V) (hy : y ∈ V)
    (adj : adjacent x y) {f : ℂ → ℝ} (cont : ContinuousOn f (tileRegion V))
    {l : ℝ} (sm : f (center x) ≤ l) (big : l ≤ f (center y)) :
    ∃ z ∈ tileRegion V, f z = l ∧ (z ∈ tile x ∨ z ∈ tile y) := by
  let m := middle x y
  let X := spoke x m '' Icc 0 1
  let Y := spoke y m '' Icc 0 1
  have both : m ∈ tile x ∩ tile y :=
    ⟨middle_tile adj,by unfold m;rw [middle_swap];exact middle_tile (adjacent_symm adj)⟩
  have inside := middle_inside hx hy adj
  have sub : X ∪ Y ⊆ tileRegion V :=
    union_subset (spoke_in hx both.1 inside).image_subset (spoke_in hy both.2 inside).image_subset
  have conn : IsPreconnected (X ∪ Y) := by
    have line (s : Site) : IsPreconnected (spoke s m '' Icc 0 1) :=
      isPreconnected_Icc.image _ (by unfold spoke;fun_prop)
    exact IsPreconnected.union m ⟨1,right_mem_Icc.mpr zero_le_one,spoke_one _ _⟩
      ⟨1,right_mem_Icc.mpr zero_le_one,spoke_one _ _⟩ (line x) (line y)
  have a : center x ∈ X ∪ Y := Or.inl ⟨0,left_mem_Icc.mpr zero_le_one,spoke_zero _ _⟩
  have b : center y ∈ X ∪ Y := Or.inr ⟨0,left_mem_Icc.mpr zero_le_one,spoke_zero _ _⟩
  obtain ⟨z,hz,eq⟩ := conn.intermediate_value a b (cont.mono sub)
    (show l ∈ Icc _ _ from ⟨sm,big⟩)
  exact ⟨z,sub hz,eq,hz.elim (fun h => Or.inl ((spoke_tile both.1).image_subset h))
    (fun h => Or.inr ((spoke_tile both.2).image_subset h))⟩

theorem walk_sweep {V T : Set Site} {x y : Site} (sub : T ⊆ V) (walk : Walk T x y)
    {f : ℂ → ℝ} (cont : ContinuousOn f (tileRegion V))
    {l : ℝ} (sm : f (center x) < l) (big : l ≤ f (center y)) :
    ∃ q ∈ T, Walk T x q ∧ ∃ z ∈ tileRegion V, f z = l ∧ z ∈ tile q := by
  obtain ⟨start,path⟩ := walk
  induction path with
  | refl => exact False.elim (sm.not_ge big)
  | @tail a b path e ih =>
    have prior : Walk T x a := ⟨start,path⟩
    rcases le_total l (f (center a)) with yes|no
    · exact ih yes
    obtain ⟨z,hz,eq,edge⟩ := edge_sweep (sub prior.target_mem) (sub e.2) e.1 cont no big
    rcases edge with hit|hit
    · exact ⟨a,prior.target_mem,prior,z,hz,eq,hit⟩
    · exact ⟨b,e.2,prior.tail e.1 e.2,z,hz,eq,hit⟩

end Crosscut
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
