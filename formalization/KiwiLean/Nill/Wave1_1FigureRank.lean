import KiwiLean.Nill.Wave1_1FigureBijection
import Mathlib.Algebra.BigOperators.Finprod

open Set
namespace KiwiLean.Wave1_1

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]

private theorem submodule_finrank_of_containing_complemented {B C W : Submodule ℝ E}
    (hBC : B ≤ C) (hc : IsCompl B W) :
    Module.finrank ℝ C = Module.finrank ℝ B + Module.finrank ℝ (C ⊓ W : Submodule ℝ E) := by
  have H : B ⊔ (C ⊓ W) = C := by
    apply le_antisymm (sup_le hBC inf_le_left)
    intro x hx
    have hx' : x ∈ B ⊔ W := by rw [hc.sup_eq_top]; trivial
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hx'
    have hv' : v ∈ C := by
      have H := C.sub_mem hx (hBC hu)
      rwa [← he,add_comm,add_sub_cancel_right] at H
    exact Submodule.mem_sup.mpr ⟨u,hu,v,⟨hv',hv⟩,he⟩
  have Hd : Disjoint B (C ⊓ W) := hc.disjoint.mono_right inf_le_right
  have H' := Submodule.finrank_sup_add_finrank_inf_eq B (C ⊓ W)
  rw [H,Hd.eq_bot,finrank_bot,add_zero] at H'
  exact H'

/-- The figure drops face dimension by the bottom dimension plus one. -/
theorem tangent_figure_linked_rank (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    {x y : E} (hx : x ∈ halfspacePolytope l b) (hy : y ∈ halfspacePolytope l b)
    (W : Submodule ℝ E) (hW : IsCompl (tangentLineality l b x) W)
    {z : W} (hz : z ∈ faceFigure l b x W)
    (hlink : ∀ i, l i y = b i ↔ l i x = b i ∧ l i (z:E) = 0) :
    Module.finrank ℝ (vectorSpan ℝ
      (activeFace (fun i : ActiveIndex l b x => (l i).comp W.subtype) 0 (faceFigure l b x W) z)) +
      Module.finrank ℝ (vectorSpan ℝ (activeFace l b (halfspacePolytope l b) x)) + 1 =
    Module.finrank ℝ (vectorSpan ℝ (activeFace l b (halfspacePolytope l b) y)) := by
  let A := ActiveIndex l b x
  let L (i : A) := (l i).comp W.subtype
  let Q := halfspacePolytope L 0
  let B := tangentLineality l b x
  let C := tangentLineality l b y
  have hBC : B ≤ C := by
    intro w hw
    apply (Submodule.mem_iInf _).mpr
    intro i
    exact (Submodule.mem_iInf _).mp hw ⟨i,(hlink i).mp i.property |>.1⟩
  have hV : tangentLineality L 0 z = (C ⊓ W).comap W.subtype := by
    ext u
    constructor
    · intro hu
      refine ⟨(Submodule.mem_iInf _).mpr ?_,u.property⟩
      intro i
      have H := (hlink i).mp i.property
      exact (Submodule.mem_iInf _).mp hu ⟨⟨i,H.1⟩,H.2⟩
    · intro hu
      apply (Submodule.mem_iInf _).mpr
      rintro ⟨i,hi⟩
      exact (Submodule.mem_iInf _).mp hu.1 ⟨i,(hlink i).mpr ⟨i.property,hi⟩⟩
  have hzQ : z ∈ Q := hz.1
  have hzero : (0 : W) ∈ activeFace L 0 Q z := ⟨fun i => by simp,fun i _ => by simp⟩
  have hzz : z ∈ activeFace L 0 Q z := ⟨hz.1,fun _ H => H⟩
  have hzV : z ∈ vectorSpan ℝ (activeFace L 0 Q z) := by
    simpa using vsub_mem_vectorSpan ℝ hzz hzero
  have hn : ∃ w ∈ vectorSpan ℝ (activeFace L 0 Q z), tangentHeight l b x W w ≠ 0 :=
    ⟨z,hzV,by rw [show tangentHeight l b x W z = 1 from hz.2]; norm_num⟩
  have H := section_activeFace_rank L 0 (tangentHeight l b x W) hzQ hn
  rw [show tangentHeight l b x W z = 1 from hz.2, ← tangentLineality_eq_direction L 0 hzQ, hV] at H
  have hE := (Submodule.comapSubtypeEquivOfLe (show C ⊓ W ≤ W from inf_le_right)).finrank_eq
  rw [hE] at H
  change Module.finrank ℝ (vectorSpan ℝ (activeFace L 0
    (Q ∩ {w | tangentHeight l b x W w = 1}) z)) + 1 = Module.finrank ℝ (C ⊓ W : Submodule ℝ E) at H
  have hsum := submodule_finrank_of_containing_complemented hBC hW
  rw [← tangentLineality_eq_direction l b hx,← tangentLineality_eq_direction l b hy]
  change Module.finrank ℝ (vectorSpan ℝ (activeFace L 0
    (Q ∩ {w | tangentHeight l b x W w = 1}) z)) + Module.finrank ℝ B + 1 = Module.finrank ℝ C
  omega

/-- Euler identity for a proper upper face interval, excluding its bottom.
This is the alternating-sum form needed by the toric g recursion. -/
theorem upper_face_interval_euler (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    {x : E} (hx : x ∈ halfspacePolytope l b)
    (hneq : activeFace l b (halfspacePolytope l b) x ≠ halfspacePolytope l b) :
    (∑ᶠ G : upperExposedFaces l b x,
      sweepWeight (Module.finrank ℝ (vectorSpan ℝ (G:Set E)) -
        Module.finrank ℝ (vectorSpan ℝ (activeFace l b (halfspacePolytope l b) x)) - 1)) = 1 := by
  classical
  obtain ⟨W,hW⟩ := (tangentLineality l b x).exists_isCompl
  obtain ⟨y,hy,hyn⟩ : ∃ y ∈ halfspacePolytope l b, y ∉ activeFace l b (halfspacePolytope l b) x := by
    by_contra! H
    exact hneq (Subset.antisymm (fun _ h => h.1) H)
  obtain ⟨z,hz,_⟩ := outside_face_projected_to_figure l b hx W hW hy hyn
  obtain ⟨e,hE⟩ := figure_upper_face_bijection l b hx W hW
  have hR (G : upperExposedFaces l b x) :
      Module.finrank ℝ (vectorSpan ℝ (e G : Set W)) =
      Module.finrank ℝ (vectorSpan ℝ (G:Set E)) -
        Module.finrank ℝ (vectorSpan ℝ (activeFace l b (halfspacePolytope l b) x)) - 1 := by
    obtain ⟨y,hy,z,hz,h1,h2,hlink⟩ := hE G
    have H := tangent_figure_linked_rank l b hx hy W hW hz hlink
    rw [h1,h2]
    omega
  have he := faceFigure_euler l b x W hW.disjoint ⟨z,hz⟩
  rw [faceEulerSum,← finsum_comp_equiv e] at he
  simpa only [Function.comp_apply,hR] using he

#print axioms tangent_figure_linked_rank
#print axioms upper_face_interval_euler
end KiwiLean.Wave1_1
