import KiwiLean.R403ZonePeel
import KiwiLean.R403FanCancellation

/-! # The exposed-face criterion for zonotopes

If all exposed faces of a polytope, including the whole set, are
centrally symmetric, peel a segment and recurse on the strictly smaller
finite fan. The converse follows by taking faces of a Minkowski sum.
-/

set_option autoImplicit false

open Set
open scoped Classical Pointwise
noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K A B : Set E}

namespace Zones

private theorem zonotope_add (h : IsZonotope K) (v : E) :
    IsZonotope (K + segment ℝ (0:E) v) := by
  obtain ⟨n,p,q,rfl⟩ := h
  refine ⟨n+1,Fin.cons 0 p,Fin.cons v q,?_⟩
  rw [Fin.sum_univ_succ,add_comm]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem zonotope_of_fan {K : Set E} (hc : IsCompact K) (hk : Convex ℝ K) (hn : K.Nonempty)
    (hf : (fan K).Finite) (hs : ∀ l, CentrallySymmetric (face K l)) :
    IsZonotope K := by
  by_cases h : K.Subsingleton
  · obtain ⟨x,hx⟩ := hn
    refine ⟨1,fun _ => x,fun _ => x,?_⟩
    simpa using h.eq_singleton_of_mem hx
  obtain ⟨B⟩ := short_face hc hn hf h
  have he := B.decomposition hc hk hf hs
  obtain ⟨g,hg,hg'⟩ := B.collision hc hn hf
  have ha := compact_edgeErosion hc B.v
  have hb := convex_edgeErosion hk B.v
  have hn' : (edgeErosion K B.v).Nonempty := ⟨B.p,B.mem⟩
  have hfan : (fan (edgeErosion K B.v + segment ℝ (0:E) B.v)).Finite := by
    rwa [← he]
  have hne : face (edgeErosion K B.v + segment ℝ (0:E) B.v) B.f ≠
      face (edgeErosion K B.v + segment ℝ (0:E) B.v) g := by rwa [← he]
  obtain ⟨hf',hd⟩ := fan_drop (compact_segment B.v) ⟨0,left_mem_segment _ _ _⟩ hfan hne hg'
  have hs' := symmetric_faces_of_peel ha hb (v := B.v) (by rwa [← he])
  rw [he]
  exact zonotope_add (zonotope_of_fan ha hb hn' hf' hs') B.v
termination_by (fan K).ncard
decreasing_by simpa only [← he] using hd

omit [NormedSpace ℝ E] in
private theorem symmetric_add (ha : CentrallySymmetric A) (hb : CentrallySymmetric B) :
    CentrallySymmetric (A+B) := by
  obtain ⟨a,h⟩ := ha
  obtain ⟨b,k⟩ := hb
  refine symmetric_of_reflect (c := a+b) ?_
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rw [show a+b+(a+b)-(x+y) = (a+a-x)+(b+b-y) by abel]
  exact add_mem_add ((h x).mp hx) ((k y).mp hy)

private theorem faces_segments (n : ℕ) (p q : Fin n → E) (l : E →L[ℝ] ℝ) :
    CentrallySymmetric (face (∑ i, segment ℝ (p i) (q i)) l) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty,Finset.sum_empty,← singleton_zero]
    exact symmetric_small (subsingleton_singleton.anti (exposed _ l).subset)
      (face_nonempty isCompact_singleton (singleton_nonempty _) l)
  | succ n ih =>
    rw [Fin.sum_univ_succ, face_sum]
    exact symmetric_add (symmetric_segment_face _ _ l)
      (ih (fun i => p i.succ) (fun i => q i.succ))

end Zones

open Zones

/-- All exposed faces of a zonotope are centrally symmetric. -/
theorem IsZonotope.symmetric_face (h : IsZonotope K) (l : E →L[ℝ] ℝ) :
    CentrallySymmetric (face K l) := by
  obtain ⟨n,p,q,rfl⟩ := h
  exact faces_segments n p q l

/-- Exposed-face characterization, with the whole body included by l = 0. -/
theorem zonotope_iff_symmetric_faces (hV : ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K)
    (hn : K.Nonempty) :
    IsZonotope K ↔ ∀ l : E →L[ℝ] ℝ, CentrallySymmetric (l.toExposed K) := by
  obtain ⟨V,hV,rfl⟩ := hV
  exact ⟨fun h => h.symmetric_face,zonotope_of_fan (hV.isCompact_convexHull ℝ)
    (convex_convexHull ℝ V) hn (finite_fan hV rfl)⟩

end KiwiLean.R403
