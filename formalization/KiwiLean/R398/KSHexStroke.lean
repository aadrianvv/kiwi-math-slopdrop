import KiwiLean.R398.KSHexActual

/-!
# Disjointness and contact of straight half-edges

The physical drawing is an injective affine image of the embedded
unit lattice drawing. In particular disjoint endpoint sets force
disjoint traces, and a single common source is the only contact of
two distinct outward edges.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular Metric Real Cardy Boundary
open scoped Classical
noncomputable section

def stroke {V : Set Site} (x y : Vertex V) := decodePlane '' edgeImage (embed x) (embed y)

def linearStep (z w : ℂ) (t : ℝ) : ℂ := z+(t:ℂ)*(w-z)

theorem step_zero (z w : ℂ) : linearStep z w 0 = z := by simp [linearStep]
theorem step_one (z w : ℂ) : linearStep z w 1 = w := by simp [linearStep]

theorem decode_edge (a b : Site) (t : ℝ) : decodePlane (edgePoint a b t) =
    linearStep (decodePlane (sitePoint a)) (decodePlane (sitePoint b)) t := by
  simp only [edgePoint,sitePoint,decodePlane,linearStep]
  push_cast
  ring

variable {V : Set Site} {x y u v : Vertex V} {e : Edge V}
variable {f : Edge V}

theorem stroke_symm (x y : Vertex V) : stroke x y = stroke y x := by
  rw [stroke,stroke,edgeImage_symm]

theorem stroke_formula (x y : Vertex V) :
    stroke x y = linearStep (actual x) (actual y) '' Icc (0:ℝ) 1 := by
  ext z
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,(decode_edge _ _ _).symm⟩
  rintro ⟨t,ht,rfl⟩
  exact ⟨_,⟨t,ht,rfl⟩,decode_edge _ _ _⟩

theorem stroke_contact (hx : (graph V).Joins e x y) (hu : (graph V).Joins f u v)
    (h : (stroke x y ∩ stroke u v).Nonempty) :
    (({x,y} : Set (Vertex V)) ∩ {u,v}).Nonempty := by
  obtain ⟨_,⟨p,hp,rfl⟩,q,hq,eq⟩ := h
  have pq := decodePlane_injective eq
  subst q
  obtain ⟨i,hi,hj⟩ := adjacent_edge_images_nonempty_implies_common_site
    (joins_embed hx) (joins_embed hu) ⟨_,hp,hq⟩
  simp only [mem_insert_iff,mem_singleton_iff] at hi hj
  rcases hi with rfl|rfl
  · exact ⟨x,by simp,by simpa using hj⟩
  exact ⟨y,by simp,by simpa using hj⟩

theorem stroke_corner (hx : (graph V).Joins e x y) (hu : (graph V).Joins f x u) (ne : y ≠ u) :
    stroke x y ∩ stroke x u ⊆ {actual x} := by
  rintro _ ⟨⟨p,hp,rfl⟩,q,hq,eq⟩
  have pq := decodePlane_injective eq
  subst q
  have same := edgeImage_common_source_inter_subset (joins_embed hx) (joins_embed hu)
    (embed.injective.ne ne) (show p ∈ _ ∩ _ from ⟨hp,hq⟩)
  exact congrArg decodePlane (show p = sitePoint (embed x) from same)

theorem actual_on_stroke (hx : (graph V).Joins e x y) :
    actual u ∈ stroke x y ↔ u = x ∨ u = y := by
  rw [stroke,actual,Set.InjOn.mem_image_iff decodePlane_injective.injOn (subset_univ _) (mem_univ _),
    sitePoint_mem_edgeImage_iff (joins_embed hx)]
  simp

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
