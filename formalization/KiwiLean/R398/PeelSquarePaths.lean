import KiwiLean.R398.PeelBanks

/-!
# Drawing colored walks in disjoint open tile regions

Draw through the midpoint of each shared edge. Use the open region
of each color separately: the traces cannot meet at corners, even
with added boundary spokes on the black side.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Banks

theorem center_in {V : Set Site} {x : Site} (hx : x ∈ V) :
    center x ∈ tileRegion V := by
  have inside := spoke_inside hx (center_tile x) (show (0:ℝ) ∈ Ico 0 1 from
    ⟨le_rfl,zero_lt_one⟩) (mem_ball_self (by norm_num))
  rwa [spoke_zero] at inside

theorem join_spoke {V : Set Site} {x : Site} {z : ℂ} (hx : x ∈ V)
    (hit : z ∈ tile x) {U : Set ℂ} (sub : tileRegion V ⊆ U) (endpt : z ∈ U) :
    JoinedIn U (center x) z := by
  apply JoinedIn.ofLine (f := spoke x z) (by unfold spoke;fun_prop) (spoke_zero _ _) (spoke_one _ _)
  rintro _ ⟨t,ht,rfl⟩
  rcases ht.2.eq_or_lt with rfl|lt
  · rwa [spoke_one]
  · exact sub (spoke_inside hx hit (show t ∈ Ico 0 1 from ⟨ht.1,lt⟩)
      (mem_ball_self (by linarith only [lt])))

theorem join_walk {V : Set Site} {x y : Site} (w : Walk V x y) :
    JoinedIn (tileRegion V) (center x) (center y) := by
  obtain ⟨start,path⟩ := w
  induction path with
  | refl => exact JoinedIn.refl (center_in start)
  | @tail a b prev edge ih =>
    have inside := (show Walk V x a from ⟨start,prev⟩).target_mem
    have mid := Crosscut.middle_inside inside edge.2 edge.1
    have hit : middle a b ∈ tile b := by rw [middle_swap];exact middle_tile (adjacent_symm edge.1)
    exact (ih.trans (join_spoke inside (middle_tile edge.1) Subset.rfl mid)).trans
      (join_spoke edge.2 hit Subset.rfl mid).symm

def capped (V : Set Site) (a b : ℂ) := tileRegion V ∪ {a,b}

theorem join_boundary {V : Set Site} {x y s t : Site} (e : adjacent x s) (f : adjacent y t)
    (w : Walk V x y) :
    JoinedIn (capped V (middle x s) (middle y t)) (middle y t) (middle x s) := by
  have sub : tileRegion V ⊆ capped V (middle x s) (middle y t) := subset_union_left
  have left := join_spoke w.1 (middle_tile e) sub (Or.inr (by simp))
  have right := join_spoke w.target_mem (middle_tile f) sub (Or.inr (by simp))
  exact ((left.symm.trans ((join_walk w).mono sub)).trans right).symm

theorem disjoint {U V : Set Site} (off : Disjoint U V) :
    Disjoint (tileRegion U) (tileRegion V) := by
  apply Set.disjoint_left.mpr
  intro z hu hv
  obtain ⟨s,hs,hit⟩ := mem_union.mp (interior_subset hu)
  exact tile_outside (show s ∉ V from Set.disjoint_left.mp off hs) hit hv

theorem in_path {F : Set ℂ} {x y : ℂ} (p : JoinedIn F x y) (t : ℝ) :
    p.somePath.extend t ∈ F := by
  have mem := mem_range_self (f := p.somePath.extend) t
  rw [Path.extend_range] at mem
  obtain ⟨s,eq⟩ := mem
  rw [← eq]
  exact p.somePath_mem s

end Banks
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
