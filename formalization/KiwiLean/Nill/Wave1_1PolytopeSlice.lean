import KiwiLean.Nill.Wave1_1SliceRank

open Set
namespace KiwiLean.Wave1_1

section
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
variable (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (f : E →ₗ[ℝ] ℝ) (c : ℝ)

noncomputable def tightSignature (x : E) : Finset I :=
  open Classical in Finset.univ.filter (fun i => l i x = b i)

def sectionCorners : Set E :=
  {x ∈ halfspacePolytope l b ∩ {x | f x = c} |
    vectorSpan ℝ (activeFace l b (halfspacePolytope l b ∩ {z | f z = c}) x) = ⊥}

theorem sectionCorners_finite : (sectionCorners l b f c).Finite := by
  classical
  apply Set.Finite.of_finite_image (f := tightSignature l b) (Set.toFinite _)
  intro x hx y hy he
  let D := halfspacePolytope l b ∩ {z | f z = c}
  let F := activeFace l b D x
  have hyF : y ∈ F := by
    refine ⟨hy.1,fun i hi => ?_⟩
    have h : i ∈ tightSignature l b x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    have hyi : i ∈ tightSignature l b y := he ▸ h
    exact (Finset.mem_filter.mp hyi).2
  have H : y-x ∈ vectorSpan ℝ F :=
    vsub_mem_vectorSpan ℝ hyF (show x ∈ F from ⟨hx.1,fun _ h => h⟩)
  have hx' : vectorSpan ℝ F = ⊥ := hx.2
  rw [hx',Submodule.mem_bot] at H
  exact (sub_eq_zero.mp H).symm

private theorem section_reaches_new_support
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    {x z : E} (hx : x ∈ halfspacePolytope l b ∩ {x | f x = c})
    (hz0 : z ≠ 0) (hz : f z = 0)
    (hlz : ∀ i, l i x = b i → l i z = 0) :
    ∃ s > (0:ℝ), x + s • z ∈ halfspacePolytope l b ∩ {x | f x = c} ∧
      tightSignature l b x ⊂ tightSignature l b (x+s • z) := by
  classical
  obtain ⟨ε,hε,hεx⟩ := activeFace_can_step l b f c hx hz hlz
  have he : x + ε • z ≠ x := by
    intro H
    have H' : ε • z = 0 := by
      have hh := congrArg (fun w : E => w-x) H
      simpa only [add_comm x,add_sub_cancel_right,sub_self] using hh
    exact hz0 ((smul_eq_zero.mp H').resolve_left hε.ne')
  obtain ⟨i,t,ht,hi,hpoint⟩ := finite_halfspace_ray_exit l b hbounded hx.1 hεx.1.1 he
  have hEq : x + t • ((x + ε • z)-x) = x + (t*ε) • z := by
    rw [show x+ε • z-x = ε • z by abel,smul_smul]
  rw [hEq] at hpoint
  refine ⟨t*ε,mul_pos (zero_lt_one.trans_le ht) hε,⟨hpoint.1,?_⟩,?_⟩
  · change f (x + (t*ε) • z) = c
    rw [map_add,map_smul,hz,smul_zero,add_zero]
    exact hx.2
  · apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun j hj => ?_,fun H => ?_⟩
    · have Hj := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [Hj,hlz j Hj]⟩
    · have H' : i ∈ tightSignature l b (x+(t*ε) • z) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpoint.2⟩
      have hxi : i ∈ tightSignature l b x := H ▸ H'
      exact hi.ne (Finset.mem_filter.mp hxi).2

private theorem section_is_spanned_by_corners_aux
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    (x : E) (hx : x ∈ halfspacePolytope l b ∩ {x | f x = c}) :
    x ∈ convexHull ℝ (sectionCorners l b f c) := by
  classical
  let D := halfspacePolytope l b ∩ {x | f x = c}
  let F := activeFace l b D x
  let C := sectionCorners l b f c
  by_cases h : vectorSpan ℝ F = ⊥
  · exact subset_convexHull ℝ C ⟨hx,h⟩
  · have H := activeFace_vectorSpan_section l b f c hx
    obtain ⟨z,hz,hz0⟩ : ∃ z ∈ vectorSpan ℝ F, z ≠ 0 := by
      by_contra! H
      exact h (le_antisymm (fun z hz => (by rw [Submodule.mem_bot]; exact H z hz)) bot_le)
    rw [show vectorSpan ℝ F = _ from H] at hz
    have hzL (i : I) (hi : l i x = b i) : l i z = 0 :=
      (Submodule.mem_iInf _).mp hz.1 ⟨i,hi⟩
    have hzf : f z = 0 := hz.2
    obtain ⟨p,hp,hxp,hps⟩ := section_reaches_new_support l b f c hbounded hx hz0 hzf hzL
    obtain ⟨q,hq,hxq,hqs⟩ := section_reaches_new_support l b f c hbounded hx
      (neg_ne_zero.mpr hz0) (by simp [hzf]) (fun i hi => by simp [hzL i hi])
    have hx₁ := section_is_spanned_by_corners_aux hbounded (x+p • z) hxp
    have hx₂ := section_is_spanned_by_corners_aux hbounded (x+q • (-z)) hxq
    have hden : 0 < p+q := add_pos hp hq
    have hcoef : q/(p+q) + p/(p+q) = 1 := by
      rw [← add_div,add_comm q,div_self hden.ne']
    have H₂ := (convex_convexHull ℝ C) hx₁ hx₂
      (div_nonneg hq.le hden.le) (div_nonneg hp.le hden.le) hcoef
    have He : (q/(p+q)) • (x+p • z) + (p/(p+q)) • (x+q • (-z)) = x := by
      have ht : (q/(p+q))*p = (p/(p+q))*q := by ring
      simp only [smul_add,smul_smul,smul_neg]
      rw [ht]
      calc
        _ = (q/(p+q)) • x + (p/(p+q)) • x := by abel
        _ = x := by rw [← add_smul,hcoef,one_smul]
    rwa [He] at H₂
termination_by Fintype.card I - (tightSignature l b x).card
decreasing_by
  all_goals
    have hle (y : E) : (tightSignature l b y).card ≤ Fintype.card I :=
      Finset.card_le_univ _
    first
    | have hp' := Finset.card_lt_card hps; have := hle (x+p • z); omega
    | have hq' := Finset.card_lt_card hqs; have := hle (x+q • (-z)); omega

/-- Any section of a bounded finite halfspace polytope is a finite convex
hull. The generating points are pinned by their exact active sets. -/
theorem section_is_finite_hull
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R) :
    ∃ C : Set E, C.Finite ∧
      halfspacePolytope l b ∩ {x | f x = c} = convexHull ℝ C := by
  refine ⟨sectionCorners l b f c,sectionCorners_finite l b f c,?_⟩
  apply Subset.antisymm
  · intro x hx
    exact section_is_spanned_by_corners_aux l b f c hbounded x hx
  · have he : halfspacePolytope l b = ⋂ i, {x | l i x ≤ b i} := by
      ext x; simp [halfspacePolytope]
    apply convexHull_min (fun _ hx => hx.1)
    simpa only [he] using (convex_iInter (fun i => convex_halfSpace_le (l i).isLinear (b i))).inter
      (convex_hyperplane f.isLinear c)

#print axioms section_is_finite_hull
end
end KiwiLean.Wave1_1
