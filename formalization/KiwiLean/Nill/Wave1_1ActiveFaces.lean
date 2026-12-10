import KiwiLean.Nill.Wave1_1FacetRestriction

open Set
namespace KiwiLean.Wave1_1

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a nonempty convex set, a single point detects which of finitely many
valid inequalities are identically tight. -/
theorem exists_exactly_tight_point
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) {G : Set E}
    (hG : Convex ℝ G) (hn : G.Nonempty) (hB : ∀ x ∈ G, ∀ i, l i x ≤ b i)
    (J : Finset I) :
    ∃ y ∈ G, ∀ i ∈ J, l i y = b i → ∀ x ∈ G, l i x = b i := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨hn.choose,hn.choose_spec,by simp⟩
  | @insert i J hi IH =>
    obtain ⟨y,hy,hprev⟩ := IH
    by_cases hh : ∀ x ∈ G, l i x = b i
    · refine ⟨y,hy,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact fun _ => hh
      · exact hprev j hj
    · push Not at hh
      obtain ⟨z,hz,hlt⟩ := hh
      have hlt' : l i z < b i := lt_of_le_of_ne (hB z hz i) hlt
      let w := (1/2:ℝ) • y + (1/2:ℝ) • z
      have hw : w ∈ G :=
        hG hy hz (by norm_num) (by norm_num) (by norm_num)
      refine ⟨w,hw,?_⟩
      intro j hj hEq
      have he : l j w = (l j y + l j z)/2 := by
        simp only [w,map_add,map_smul,smul_eq_mul]
        ring
      have H : l j y = b j ∧ l j z = b j := by
        have L := hB y hy j
        have M := hB z hz j
        constructor <;> linarith
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hlt'.ne H.2).elim
      · exact hprev j hj H.1

/-- Every nonempty exposed face of a hyperplane section of a bounded
finite H-polytope is determined by the ambient inequalities tight on it.
The section hyperplane need not itself be supporting. -/
theorem exposed_section_active_representation [FiniteDimensional ℝ E] [Fintype I]
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) {D G : Set E}
    (hD : D = halfspacePolytope l b ∩ {x | f x = c})
    (hG : IsExposed ℝ D G) (hn : G.Nonempty) :
    ∃ y ∈ G, G = {x ∈ D | ∀ i, l i y = b i → l i x = b i} := by
  classical
  have hDP : D ⊆ halfspacePolytope l b := hD ▸ inter_subset_left
  have hdconv : Convex ℝ D := by
    rw [hD]
    apply Convex.inter _ (convex_hyperplane f.isLinear c)
    rw [show halfspacePolytope l b = ⋂ i, {x | l i x ≤ b i} by ext x; simp [halfspacePolytope]]
    exact convex_iInter (fun i => convex_halfSpace_le (l i).isLinear _)
  obtain ⟨g,d,_,hGe⟩ := exposed_normal_form hG hn
  have hgconv : Convex ℝ G := by
    rw [hGe]
    exact hdconv.inter (convex_hyperplane g.toLinearMap.isLinear d)
  obtain ⟨y,hy,hyT⟩ := exists_exactly_tight_point l b hgconv hn
    (fun x hx => hDP (hG.subset hx)) Finset.univ
  have hdet : ∀ i, l i y = b i → ∀ x ∈ G, l i x = b i :=
    fun i => hyT i (Finset.mem_univ _)
  refine ⟨y,hy,?_⟩
  ext x
  refine ⟨fun hx => ⟨hG.subset hx,fun i hi => hdet i hi x hx⟩,?_⟩
  rintro ⟨hxD,hxt⟩
  by_contra hxG
  obtain ⟨i,hi,hGi⟩ := exists_ambient_support_containing_subface l b hbounded f c
    hD hG hy hxD hxG hdet
  exact hi.ne (hxt i (hGi hy).2)

/-- The active inequalities at a point specify the smallest face
containing it, in both the original polytope and its slices. -/
def activeFace (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (D : Set E) (y : E) : Set E :=
  {x ∈ D | ∀ i, l i y = b i → l i x = b i}

theorem activeFace_isExposed [FiniteDimensional ℝ E] [Fintype I]
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) {D : Set E}
    (hD : D ⊆ halfspacePolytope l b) (y : E) :
    IsExposed ℝ D (activeFace l b D y) := by
  classical
  let K := Finset.univ.filter fun i => l i y = b i
  let L : E →ₗ[ℝ] ℝ := ∑ i ∈ K, l i
  let B : ℝ := ∑ i ∈ K, b i
  have he (x : E) (hx : x ∈ D) : L x = B ↔ ∀ i, l i y = b i → l i x = b i := by
    have hl (i : I) : l i x ≤ b i := hD hx i
    have hs : ∑ i ∈ K, (b i-l i x) = B - L x := by
      simp [B,L,Finset.sum_sub_distrib,LinearMap.sum_apply]
    constructor
    · intro h i hi
      have H : ∑ i ∈ K, (b i-l i x) = 0 := by rw [hs,h,sub_self]
      have H' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hl i))).mp H
        i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
      exact (sub_eq_zero.mp H').symm
    · intro H
      simp only [L,B,LinearMap.sum_apply]
      exact Finset.sum_congr rfl (fun i hi => H i (Finset.mem_filter.mp hi).2)
  intro hn
  obtain ⟨z,hz,ht⟩ := hn
  have hzB : L z = B := (he z hz).mpr ht
  have hB (x : E) (hx : x ∈ D) : L x ≤ B := by
    simp only [L,B,LinearMap.sum_apply]
    exact Finset.sum_le_sum (fun i _ => hD hx i)
  refine ⟨L.toContinuousLinearMap,?_⟩
  ext x
  exact ⟨fun ⟨hx,h⟩ => ⟨hx,fun q hq => (hB q hq).trans_eq ((he x hx).mpr h).symm⟩,
    fun ⟨hx,h⟩ => ⟨hx,(he x hx).mp ((hB x hx).antisymm (hzB ▸ h z hz))⟩⟩

theorem activeFace_minimal_in_section [FiniteDimensional ℝ E] [Fintype I]
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) {D G : Set E}
    (hD : D = halfspacePolytope l b ∩ {x | f x = c})
    (hG : IsExposed ℝ D G) {y : E} (hy : y ∈ G) :
    activeFace l b D y ⊆ G := by
  obtain ⟨z,hz,hzE⟩ := exposed_section_active_representation l b hbounded f c hD hG ⟨y,hy⟩
  have H : y ∈ {x ∈ D | ∀ i, l i z = b i → l i x = b i} := hzE ▸ hy
  intro x hx
  rw [hzE]
  exact ⟨hx.1,fun i hi => hx.2 i (H.2 i hi)⟩

/-- Intersecting the ambient active face with a slice gives the active
face in the slice, using the same tight inequalities. -/
theorem activeFace_section (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (D Q : Set E) (y : E) :
    activeFace l b (D ∩ Q) y = activeFace l b D y ∩ Q := by
  ext x
  change ((x ∈ D ∧ x ∈ Q) ∧ _) ↔ ((x ∈ D ∧ _) ∧ x ∈ Q)
  tauto

#print axioms activeFace_isExposed
#print axioms activeFace_minimal_in_section
#print axioms activeFace_section
#print axioms exists_exactly_tight_point
#print axioms exposed_section_active_representation
end KiwiLean.Wave1_1
