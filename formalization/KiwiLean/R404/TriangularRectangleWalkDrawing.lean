import KiwiLean.R404.TriangularRectangleWalkTrim
import KiwiLean.R404.TriangularSingleContactNesting

/-! Straight unit-edge drawings of disjoint triangular site sets
are disjoint. A walk in the lattice rectangle gives a continuous
polygonal path in the literal straight-sided real rectangle. -/

noncomputable section

open Set Relation Function
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular

def planeAxisRectangle (a b c d : ℤ) : Set Plane :=
  Set.Icc (a:ℝ) (b:ℝ) ×ˢ Set.Icc (c:ℝ) (d:ℝ)

def rectangularWalkDrawing (U : Set Site) : Set Plane :=
  (sitePoint '' U) ∪ ⋃ e : {e : Site × Site // adjacent e.1 e.2 ∧ e.1 ∈ U ∧ e.2 ∈ U},
    edgeImage e.val.1 e.val.2

private theorem drawing_image_of_mem {U : Set Site} {z : Site} (hz : z ∈ U) :
    sitePoint z ∈ rectangularWalkDrawing U :=
  Or.inl ⟨z,hz,rfl⟩

theorem rectangularWalkDrawing_disjoint {U V : Set Site} (h : Disjoint U V) :
    Disjoint (rectangularWalkDrawing U) (rectangularWalkDrawing V) := by
  apply Set.disjoint_left.mpr
  intro z hz hV
  rcases hz with hSite | hEdge
  · obtain ⟨u,hu,rfl⟩ := hSite
    rcases hV with hSite | hEdge
    · obtain ⟨v,hv,he⟩ := hSite
      exact Set.disjoint_left.mp h hu (sitePoint_injective he ▸ hv)
    · obtain ⟨e,he⟩ := Set.mem_iUnion.mp hEdge
      have hh := (sitePoint_mem_edgeImage_iff e.property.1).mp he
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hh
      exact Set.disjoint_left.mp h hu (hh.elim (fun h => h.symm ▸ e.property.2.1)
        (fun h => h.symm ▸ e.property.2.2))
  · obtain ⟨e,he⟩ := Set.mem_iUnion.mp hEdge
    rcases hV with hSite | hEdge
    · obtain ⟨v,hv,rfl⟩ := hSite
      have hh := (sitePoint_mem_edgeImage_iff e.property.1).mp he
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hh
      exact Set.disjoint_left.mp h (hh.elim (fun h => h.symm ▸ e.property.2.1)
        (fun h => h.symm ▸ e.property.2.2)) hv
    · obtain ⟨f,hf⟩ := Set.mem_iUnion.mp hEdge
      obtain ⟨w,hw₁,hw₂⟩ :=
        adjacent_edge_images_nonempty_implies_common_site e.property.1 f.property.1 ⟨z,he,hf⟩
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw₁ hw₂
      exact Set.disjoint_left.mp h
        (hw₁.elim (fun h => h.symm ▸ e.property.2.1) (fun h => h.symm ▸ e.property.2.2))
        (hw₂.elim (fun h => h.symm ▸ f.property.2.1) (fun h => h.symm ▸ f.property.2.2))

theorem Walk.joinedIn_drawing {U : Set Site} {u v : Site} (h : Walk U u v) :
    JoinedIn (rectangularWalkDrawing U) (sitePoint u) (sitePoint v) := by
  obtain ⟨hu,hW⟩ := h
  induction hW with
  | refl => exact JoinedIn.refl (drawing_image_of_mem hu)
  | @tail x y hBefore hEdge ih =>
    have hx : x ∈ U := Walk.target_mem ⟨hu,hBefore⟩
    have hc : Continuous (edgePoint x y) := by unfold edgePoint; fun_prop
    have H : JoinedIn (rectangularWalkDrawing U) (sitePoint x) (sitePoint y) := by
      refine JoinedIn.ofLine hc.continuousOn ?_ ?_ ?_
      · simp [edgePoint,sitePoint]
      · simp [edgePoint,sitePoint]
      · rintro w ⟨t,ht,rfl⟩
        exact Or.inr (mem_iUnion.mpr ⟨⟨(x,y),hEdge.1,hx,hEdge.2⟩,⟨t,ht,rfl⟩⟩)
    exact ih.trans H

theorem sitePoint_mem_planeAxisRectangle {a b c d : ℤ} {z : Site}
    (h : z ∈ latticeAxisRectangle a b c d) : sitePoint z ∈ planeAxisRectangle a b c d := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  change ((a:ℝ) ≤ (z.1:ℝ) ∧ (z.1:ℝ) ≤ (b:ℝ)) ∧ ((c:ℝ) ≤ (z.2:ℝ) ∧ (z.2:ℝ) ≤ (d:ℝ))
  exact ⟨⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩,⟨by exact_mod_cast h₃,by exact_mod_cast h₄⟩⟩

theorem rectangularWalkDrawing_subset_rectangle {a b c d : ℤ} {U : Set Site}
    (hU : U ⊆ latticeAxisRectangle a b c d) :
    rectangularWalkDrawing U ⊆ planeAxisRectangle a b c d := by
  intro z hz
  rcases hz with hz | hz
  · obtain ⟨x,hx,rfl⟩ := hz
    exact sitePoint_mem_planeAxisRectangle (hU hx)
  · obtain ⟨e,he⟩ := Set.mem_iUnion.mp hz
    obtain ⟨t,ht,rfl⟩ := he
    have h₁ := sitePoint_mem_planeAxisRectangle (hU e.property.2.1)
    have h₂ := sitePoint_mem_planeAxisRectangle (hU e.property.2.2)
    have hc : Convex ℝ (planeAxisRectangle a b c d) := (convex_Icc _ _).prod (convex_Icc _ _)
    have H := hc h₁ h₂ (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t = (1:ℝ))
    have E : edgePoint e.val.1 e.val.2 t = (1-t) • sitePoint e.val.1 + t • sitePoint e.val.2 := by
      apply Prod.ext <;> simp only [edgePoint,sitePoint,Prod.fst_add,Prod.snd_add,
        Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
    exact E.symm ▸ H

#print axioms rectangularWalkDrawing_disjoint
#print axioms Walk.joinedIn_drawing

end KiwiLean.R404.Triangular

