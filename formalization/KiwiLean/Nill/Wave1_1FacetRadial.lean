import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

open Set
namespace KiwiLean.Wave1_1

section FiniteHalfspaces
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)

def halfspacePolytope : Set E := {x | ∀ i, l i x ≤ b i}

def supportedFacet (i : I) : Set E := {x ∈ halfspacePolytope l b | l i x = b i}

/-- A ray from a point of a bounded finite halfspace intersection meets
a supporting section that does not contain the ray's origin. -/
theorem finite_halfspace_ray_exit [Fintype I]
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    {a x : E} (ha : a ∈ halfspacePolytope l b) (hx : x ∈ halfspacePolytope l b)
    (hne : x ≠ a) :
    ∃ i t, (1 : ℝ) ≤ t ∧ l i a < b i ∧ a + t • (x-a) ∈ supportedFacet l b i := by
  classical
  let d := x-a
  let S : Finset I := Finset.univ.filter fun i => 0 < l i d
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hS : S.Nonempty := by
    by_contra hn
    have hD (i : I) : l i d ≤ 0 := by
      apply le_of_not_gt
      intro hi
      exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    obtain ⟨R,hR⟩ := hbounded
    let t := (R + ‖a‖ + 1)/‖d‖
    have ht : 0 ≤ t := div_nonneg (by linarith [hR a ha,norm_nonneg a]) hdpos.le
    have hy : a+t • d ∈ halfspacePolytope l b := by
      intro i
      simp only [map_add,map_smul,smul_eq_mul]
      linarith [ha i,mul_nonpos_of_nonneg_of_nonpos ht (hD i)]
    have hnorm : ‖t • d‖ ≤ R + ‖a‖ := by
      have H := norm_sub_le (a+t • d) a
      have H' : a + t • d - a = t • d := by abel
      rw [H'] at H
      exact H.trans (by linarith [hR _ hy])
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,div_mul_cancel₀ _ hdpos.ne'] at hnorm
    linarith
  let T (i : I) := (b i-l i a)/l i d
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S T hS
  have hdi := (Finset.mem_filter.mp hi).2
  have h1 : 1 ≤ T i := by
    apply (le_div_iff₀ hdi).mpr
    have H := hx i
    simp only [one_mul,d,map_sub]
    linarith
  have ht0 : 0 ≤ T i := zero_le_one.trans h1
  have hstrict : l i a < b i := by
    have H := (le_div_iff₀ hdi).mp h1
    linarith
  refine ⟨i,T i,h1,hstrict,⟨?_,?_⟩⟩
  · intro j
    change l j (a + T i • d) ≤ b j
    simp only [map_add,map_smul,smul_eq_mul]
    by_cases h : 0 < l j d
    · have H := (le_div_iff₀ h).mp (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      linarith
    · linarith [ha j,mul_nonpos_of_nonneg_of_nonpos ht0 (le_of_not_gt h)]
  · change l i (a + T i • d) = b i
    rw [map_add,map_smul,smul_eq_mul]
    dsimp [T]
    rw [div_mul_cancel₀ _ hdi.ne']
    ring

/-- If a nonapex point lies on two rays to apex-excluding supporting
sections, the endpoints coincide. This gives face-to-face coning. -/
theorem ray_endpoint_unique {a x y z : E} {i j : I}
    (hai : l i a < b i) (haj : l j a < b j)
    (hy : y ∈ supportedFacet l b i) (hz : z ∈ supportedFacet l b j)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hxy : x-a = s • (y-a)) (hxz : x-a = t • (z-a)) : y = z := by
  have hl (k : I) : s*(l k y-l k a) = t*(l k z-l k a) := by
    have H := congrArg (l k) (hxy.symm.trans hxz)
    simpa only [map_smul,map_sub,smul_eq_mul] using H
  have hst : s ≤ t := by
    have H := hl i
    rw [hy.2] at H
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hai)
    calc
      s * (b i-l i a) = t * (l i z-l i a) := H
      _ ≤ t * (b i-l i a) := mul_le_mul_of_nonneg_left (sub_le_sub_right (hz.1 i) _) ht.le
  have hts : t ≤ s := by
    have H := hl j
    rw [hz.2] at H
    apply le_of_mul_le_mul_right _ (sub_pos.mpr haj)
    calc
      t * (b j-l j a) = s * (l j y-l j a) := H.symm
      _ ≤ s * (b j-l j a) := mul_le_mul_of_nonneg_left (sub_le_sub_right (hy.1 j) _) hs.le
  have hsame : s = t := hst.antisymm hts
  have H : s • (y-a) = s • (z-a) := hxy.symm.trans (hsame ▸ hxz)
  have He := congrArg (fun w : E => s⁻¹ • w) H
  simpa only [smul_smul,inv_mul_cancel₀ hs.ne',one_smul,sub_left_inj] using He

/-- Radial join with the apex retained even for an empty base. -/
def coneAt (a : E) (S : Set E) : Set E := {a} ∪ convexJoin ℝ {a} S

theorem nonapex_mem_cone {a x : E} {S : Set E} (hne : x ≠ a) :
    x ∈ coneAt a S ↔ ∃ y ∈ S, ∃ s ∈ Ioc (0 : ℝ) 1, x-a = s • (y-a) := by
  unfold coneAt
  simp only [mem_union, mem_singleton_iff, hne, false_or, mem_convexJoin]
  constructor
  · rintro ⟨c,rfl,y,hy,hseg⟩
    rw [segment_eq_image_lineMap] at hseg
    obtain ⟨s,hs,hx⟩ := hseg
    rw [AffineMap.lineMap_apply_module'] at hx
    have hs' : 0 < s := by
      by_contra h
      have h0 := (le_of_not_gt h).antisymm hs.1
      simp [h0] at hx
      exact hne hx.symm
    exact ⟨y,hy,s,⟨hs',hs.2⟩,by rw [← hx,add_sub_cancel_right]⟩
  · rintro ⟨y,hy,s,hs,hx⟩
    refine ⟨a,rfl,y,hy,?_⟩
    rw [segment_eq_image_lineMap]
    exact ⟨s,⟨hs.1.le,hs.2⟩,by rw [AffineMap.lineMap_apply_module',← hx,sub_add_cancel]⟩

theorem coning_covers_halfspace_polytope [Fintype I]
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    {a : E} (ha : a ∈ halfspacePolytope l b) :
    halfspacePolytope l b = {a} ∪ ⋃ i : {i : I // l i a < b i}, coneAt a (supportedFacet l b i) := by
  ext x
  by_cases h : x = a
  · subst x
    simp [ha]
  simp only [mem_union,mem_singleton_iff,h,false_or,mem_iUnion]
  constructor
  · intro hx
    obtain ⟨i,t,ht,hi,hy⟩ := finite_halfspace_ray_exit l b hbounded ha hx h
    have ht' : 0 < t := zero_lt_one.trans_le ht
    refine ⟨⟨i,hi⟩,(nonapex_mem_cone h).mpr ⟨a+t • (x-a),hy,t⁻¹,
      ⟨inv_pos.mpr ht',inv_le_one_of_one_le₀ ht⟩,?_⟩⟩
    rw [add_comm a,add_sub_cancel_right,smul_smul,inv_mul_cancel₀ ht'.ne',one_smul]
  · rintro ⟨i,hx⟩
    obtain ⟨y,hy,s,hs,hxy⟩ := (nonapex_mem_cone h).mp hx
    intro j
    have eq : x = (1-s) • a + s • y := by
      calc
        x = s • (y-a) + a := by rw [← hxy,sub_add_cancel]
        _ = _ := (AffineMap.lineMap_apply_module' a y s).symm.trans (AffineMap.lineMap_apply_module a y s)
    rw [eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have H₁ := mul_le_mul_of_nonneg_left (ha j) (sub_nonneg.mpr hs.2)
    have H₂ := mul_le_mul_of_nonneg_left (hy.1 j) hs.1.le
    linarith

theorem coneAt_inter_of_facet_subsets {a : E} {i j : I} {S T : Set E}
    (hi : l i a < b i) (hj : l j a < b j)
    (hS : S ⊆ supportedFacet l b i) (hT : T ⊆ supportedFacet l b j) :
    coneAt a S ∩ coneAt a T = coneAt a (S ∩ T) := by
  ext x
  by_cases hx : x = a
  · subst x; simp [coneAt]
  simp only [mem_inter_iff,nonapex_mem_cone hx]
  constructor
  · rintro ⟨⟨y,hy,s,hs,hxy⟩,⟨z,hz,t,ht,hxz⟩⟩
    have he := ray_endpoint_unique l b hi hj (hS hy) (hT hz) hs.1 ht.1 hxy hxz
    exact ⟨y,⟨hy,he ▸ hz⟩,s,hs,hxy⟩
  · rintro ⟨y,⟨hy,hz⟩,s,hs,hxy⟩
    exact ⟨⟨y,hy,s,hs,hxy⟩,⟨y,hz,s,hs,hxy⟩⟩

/-- A supporting section containing the apex commutes with radial coning. -/
theorem coneAt_inter_support_contains {a : E} {S : Set E} (f : E →ₗ[ℝ] ℝ) (c : ℝ)
    (ha : f a = c) :
    coneAt a S ∩ {x | f x = c} = coneAt a (S ∩ {x | f x = c}) := by
  ext x
  by_cases hx : x = a
  · subst x; simp [coneAt,ha]
  simp only [mem_inter_iff,mem_ofPred_eq,nonapex_mem_cone hx]
  constructor
  · rintro ⟨⟨y,hy,s,hs,he⟩,hfx⟩
    have H := congrArg f he
    rw [map_sub,map_smul,map_sub,smul_eq_mul,ha,hfx,sub_self,eq_comm] at H
    exact ⟨y,⟨hy,sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hs.1.ne')⟩,s,hs,he⟩
  · rintro ⟨y,⟨hy,hfy⟩,s,hs,he⟩
    have H := congrArg f he
    rw [map_sub,map_smul,map_sub,ha,hfy,sub_self,smul_zero,sub_eq_zero] at H
    exact ⟨⟨y,hy,s,hs,he⟩,H⟩

/-- A supporting section excluding the apex meets the cone only in its base. -/
theorem coneAt_inter_support_excludes {a : E} {S : Set E} (f : E →ₗ[ℝ] ℝ) (c : ℝ)
    (ha : f a < c) (hsupp : ∀ x ∈ S, f x ≤ c) :
    coneAt a S ∩ {x | f x = c} = S ∩ {x | f x = c} := by
  ext x
  by_cases hx : x = a
  · subst x; simp [ha.ne]
  simp only [mem_inter_iff,mem_ofPred_eq,nonapex_mem_cone hx]
  constructor
  · rintro ⟨⟨y,hy,s,hs,he⟩,hfx⟩
    have H := congrArg f he
    rw [map_sub,map_smul,map_sub,smul_eq_mul,hfx] at H
    have hle := mul_le_mul_of_nonneg_left (sub_le_sub_right (hsupp y hy) (f a)) hs.1.le
    have hs' : 1 ≤ s := by
      apply le_of_mul_le_mul_right _ (sub_pos.mpr ha)
      rw [one_mul]
      exact H.le.trans hle
    have hs1 := hs.2.antisymm hs'
    rw [hs1,one_smul,sub_left_inj] at he
    exact ⟨he.symm ▸ hy,hfx⟩
  · rintro ⟨hxS,hfx⟩
    exact ⟨⟨x,hxS,1,⟨zero_lt_one,le_rfl⟩,by rw [one_smul]⟩,hfx⟩

#print axioms coneAt_inter_support_contains
#print axioms coneAt_inter_support_excludes
#print axioms coning_covers_halfspace_polytope
#print axioms coneAt_inter_of_facet_subsets
#print axioms finite_halfspace_ray_exit
#print axioms ray_endpoint_unique
end FiniteHalfspaces
end KiwiLean.Wave1_1
