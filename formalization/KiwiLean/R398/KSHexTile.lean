import KiwiLean.R398.KSHexHub
import KiwiLean.R398.KSHexObservable
import KiwiLean.R398.KSHexShadow
import KiwiLean.R398.KSHexBoundary

/-!
# Physical edges lie in the two incident closed tiles

A boundary half-edge lies in the actual topological frontier. In
contrast, at a full star the center lies strictly in the domain.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular Metric Real Cardy Boundary
open scoped Classical
noncomputable section

variable {V : Set Site} {x y u v : Vertex V} {e : Edge V}

theorem stroke_face (e : Edge V) (b : Bool) :
    stroke (left e) (right e) ⊆ tile (face e.val.1 b) := by
  have a : actual (left e) ∈ tile (face e.val.1 b) := by
    rw [actual_left,hub_tile]
    simpa only [sideAt_triAt] using around_side (triAt e.val) e.val.1.2 b
  have c : actual (right e) ∈ tile (face e.val.1 b) := by
    rw [actual_right]
    cases b
    · exact point_face (Or.inl rfl)
    exact point_face (Or.inr rfl)
  rw [stroke_formula]
  rintro _ ⟨t,ht,rfl⟩
  have eq : linearStep (actual (left e)) (actual (right e)) t =
      (1-t) • actual (left e) + t • actual (right e) := by
    rw [linearStep,Complex.real_smul,Complex.real_smul];push_cast;ring
  rw [eq]
  exact tile_convex _ a c (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem stroke_mem (e : Edge V) :
    stroke (left e) (right e) ⊆ closure (tileRegion V) := by
  rcases e.property with a|b
  · exact (stroke_face e false).trans (tile_subset_closure a)
  exact (stroke_face e true).trans (tile_subset_closure b)

theorem actual_mem (x : Vertex V) : actual x ∈ closure (tileRegion V) := by
  rcases x.property with ⟨e,eq⟩|⟨e,eq⟩
  · exact stroke_mem e ((actual_on_stroke (e := e) (Or.inl ⟨rfl,rfl⟩)).mpr
      (Or.inl (Subtype.ext eq.symm)))
  exact stroke_mem e ((actual_on_stroke (e := e) (Or.inl ⟨rfl,rfl⟩)).mpr
    (Or.inr (Subtype.ext eq.symm)))

theorem stroke_frontier [Finite V] (cut : (exposedBits V).val e = 1) :
    stroke (left e) (right e) ⊆ frontier (tileRegion V) := by
  intro z hz
  rw [frontier_tiles]
  refine ⟨by rw [← closure_tiles];exact stroke_mem e hz,?_⟩
  rcases (exposedBits_one_iff e).mp cut with a|b
  · exact mem_union.mpr ⟨_,a.2,stroke_face e true hz⟩
  exact mem_union.mpr ⟨_,b.2,stroke_face e false hz⟩

theorem Full.nearby {t : Tri} (h : Full (V := V) t) {s : Site} (hs : around t s) : s ∈ V := by
  have a := h 0
  have b := h 1
  obtain ⟨p,c⟩ := t
  cases c <;> simp [around,sideAt,sideShift,face₀,face₁,add_comm,add_left_comm] at a b hs <;> grind

theorem Full.hub_inside {t : Tri} (h : Full (V := V) t) : hub t ∈ tileRegion V := by
  by_contra off
  have hit : hub t ∈ unionTiles Vᶜ := by rw [← outside_tiles];exact off
  obtain ⟨s,hs,sz⟩ := mem_union.mp hit
  exact hs (h.nearby (hub_tile.mp sz))

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
