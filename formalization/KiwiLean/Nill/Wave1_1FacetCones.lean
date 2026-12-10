import Mathlib.Analysis.Convex.Join
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Set
open scoped Pointwise

noncomputable section
namespace KiwiLean.Wave1_1

variable {E I : Type*} [AddCommGroup E] [Module ℝ E]
variable (u : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)

def halfspacePolyhedron : Set E := {x | ∀ i, u i x ≤ b i}

def volumeSupportedFacet (i : I) : Set E := {x ∈ halfspacePolyhedron u b | u i x = b i}

def facetCone (c : E) (i : I) : Set E :=
  ⋃ y ∈ volumeSupportedFacet u b i, segment ℝ c y

variable {u b}

/-- A point other than the strict centre lies in some facet cone, provided
its ray increases at least one of the finitely many defining functionals. -/
theorem mem_some_facetCone [Fintype I] {c x : E}
    (hc : ∀ i, u i c < b i) (hx : x ∈ halfspacePolyhedron u b)
    (hincr : ∃ i, 0 < u i (x-c)) :
    ∃ i, x ∈ facetCone u b c i := by
  classical
  let S := Finset.univ.filter (fun i => 0 < u i (x-c))
  let r : I → ℝ := fun i => (b i-u i c)/(u i (x-c))
  obtain ⟨i,hi⟩ := hincr
  have hn : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image r hn
  have hjp : 0 < u j (x-c) := (Finset.mem_filter.mp hj).2
  have ht : 1 ≤ r j := by
    dsimp [r]
    apply (le_div_iff₀ hjp).mpr
    have := hx j
    rw [map_sub]
    linarith
  let y := c + r j • (x-c)
  have hy (k : I) : u k y = u k c + r j * u k (x-c) := by
    simp [y]
  have hface : y ∈ volumeSupportedFacet u b j := by
    refine ⟨?_, ?_⟩
    · intro k
      rw [hy]
      by_cases hp : 0 < u k (x-c)
      · have hk : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
        have hle := (le_div_iff₀ hp).mp (hmin k hk)
        linarith
      · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_gt hp))).trans (hc k).le
    · rw [hy]
      dsimp [r]
      rw [div_mul_cancel₀ _ hjp.ne']
      ring
  refine ⟨j, mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hface, ?_⟩⟩⟩
  let t := (r j)⁻¹
  have hpos : 0 < r j := by linarith
  refine ⟨1-t,t,sub_nonneg.mpr (inv_le_one_of_one_le₀ ht),inv_nonneg.mpr hpos.le,by ring,?_⟩
  rw [show y = c + r j • (x-c) by rfl, smul_add, smul_smul, inv_mul_cancel₀ hpos.ne',
    ← add_assoc, ← add_smul]
  simp [sub_add_cancel]

/-- Every overlap between two facet cones satisfies the linear relation
obtained by dividing the two supporting functionals by their heights. -/
theorem facetCone_inter_relation {c x : E} {i j : I}
    (hi : u i c < b i) (hj : u j c < b j)
    (hxi : x ∈ facetCone u b c i) (hxj : x ∈ facetCone u b c j) :
    (b j-u j c)*(u i x-u i c) = (b i-u i c)*(u j x-u j c) := by
  simp only [facetCone, mem_iUnion] at hxi hxj
  obtain ⟨yi,⟨hypi,hyi⟩,s,t,hs,ht,hst,hxyi⟩ := hxi
  obtain ⟨yj,⟨hypj,hyj⟩,s',t',hs',ht',hst',hxyj⟩ := hxj
  have lin (k : I) :
      u k x - u k c = t*(u k yi-u k c) := by
    rw [← hxyi, map_add, map_smul, map_smul]
    change s * u k c + t * u k yi - u k c = _
    linear_combination u k c * hst
  have lin' (k : I) :
      u k x - u k c = t'*(u k yj-u k c) := by
    rw [← hxyj, map_add, map_smul, map_smul]
    change s' * u k c + t' * u k yj - u k c = _
    linear_combination u k c * hst'
  have h1i := lin i
  have h1j := lin j
  have h2i := lin' i
  have h2j := lin' j
  rw [hyi] at h1i
  rw [hyj] at h2j
  have hle : t ≤ t' := (mul_le_mul_iff_left₀ (sub_pos.mpr hi)).mp
    (calc t * (b i-u i c) = u i x-u i c := h1i.symm
      _ = t'*(u i yj-u i c) := h2i
      _ ≤ t' * (b i-u i c) := mul_le_mul_of_nonneg_left (sub_le_sub_right (hypj i) _) ht')
  have hge : t' ≤ t := (mul_le_mul_iff_left₀ (sub_pos.mpr hj)).mp
    (calc t' * (b j-u j c) = u j x-u j c := h2j.symm
      _ = t*(u j yi-u j c) := h1j
      _ ≤ t * (b j-u j c) := mul_le_mul_of_nonneg_left (sub_le_sub_right (hypi j) _) ht)
  rw [h1i,h2j,le_antisymm hge hle]
  ring

section Measure

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {v : I → V →ₗ[ℝ] ℝ} {a : I → ℝ} {c x : V}

/-- Boundedness certifies the increasing-functional premise on every nonzero ray. -/
theorem ray_increases_of_bounded
    (hb : Bornology.IsBounded (halfspacePolyhedron v a))
    (hc : ∀ i, v i c ≤ a i) (hx : x ≠ c) :
    ∃ i, 0 < v i (x-c) := by
  by_contra! h
  obtain ⟨R,hR⟩ := hb.subset_closedBall c
  have hn : 0 < ‖x-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let t := (max R 0 + 1)/‖x-c‖
  have ht : 0 ≤ t := div_nonneg (by positivity) hn.le
  let y := c + t • (x-c)
  have hy : y ∈ halfspacePolyhedron v a := by
    intro i
    change v i (c+t • (x-c)) ≤ a i
    rw [map_add, map_smul]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (h i))).trans (hc i)
  have hd := Metric.mem_closedBall.mp (hR hy)
  rw [dist_eq_norm, show y-c = t • (x-c) by dsimp [y]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at hd
  have heq : t * ‖x-c‖ = max R 0 + 1 := div_mul_cancel₀ _ hn.ne'
  rw [heq] at hd
  linarith [le_max_left R 0]

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- Distinct normalized supporting forms imply facet cones overlap only on
a Haar-null hyperplane. This works for arbitrary (not only lattice) centres. -/
theorem facetCone_inter_measure_zero (μ : Measure V) [μ.IsAddHaarMeasure] {i j : I}
    (hi : v i c < a i) (hj : v j c < a j)
    (hne : (a j-v j c) • v i - (a i-v i c) • v j ≠ 0) :
    μ (facetCone v a c i ∩ facetCone v a c j) = 0 := by
  let f := (a j-v j c) • v i - (a i-v i c) • v j
  have hs : facetCone v a c i ∩ facetCone v a c j ⊆ c +ᵥ (f.ker : Set V) := by
    intro x hx
    refine ⟨x-c, ?_, ?_⟩
    · change f (x-c) = 0
      have h := facetCone_inter_relation hi hj hx.1 hx.2
      simp only [f, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, smul_eq_mul]
      linarith
    · change c+(x-c)=x
      abel
  have hzero : μ (f.ker : Set V) = 0 :=
    Measure.addHaar_submodule μ _ (fun h => hne (LinearMap.ker_eq_top.mp h))
  exact le_antisymm ((measure_mono hs).trans (by rw [measure_vadd,hzero])) bot_le

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
/-- A bounded polyhedron with a strict centre is the union of its facet cones.
Duplicate or redundant inequalities need not be excluded for the covering itself. -/
theorem eq_iUnion_facetCone [Fintype I]
    (hb : Bornology.IsBounded (halfspacePolyhedron v a))
    (hc : ∀ i, v i c < a i)
    (hn : ∃ x ∈ halfspacePolyhedron v a, x ≠ c) :
    halfspacePolyhedron v a = ⋃ i, facetCone v a c i := by
  ext x
  constructor
  · intro hx
    by_cases he : x = c
    · obtain ⟨z,hz,hne⟩ := hn
      obtain ⟨i,hi⟩ := mem_some_facetCone hc hz (ray_increases_of_bounded hb
        (fun i => (hc i).le) hne)
      simp only [facetCone, mem_iUnion] at hi ⊢
      obtain ⟨y,hy,_⟩ := hi
      exact ⟨i,y,hy,he ▸ left_mem_segment ℝ c y⟩
    · obtain ⟨i,hi⟩ := mem_some_facetCone hc hx
        (ray_increases_of_bounded hb (fun i => (hc i).le) he)
      exact mem_iUnion.mpr ⟨i,hi⟩
  · simp only [facetCone, mem_iUnion]
    rintro ⟨i,y,⟨hy,_⟩,s,t,hs,ht,hst,rfl⟩
    intro j
    rw [map_add, map_smul, map_smul]
    change s * v j c + t * v j y ≤ a j
    calc
      _ ≤ s * a j + t * a j := add_le_add (mul_le_mul_of_nonneg_left (hc j).le hs)
        (mul_le_mul_of_nonneg_left (hy j) ht)
      _ = a j := by rw [← add_mul,hst,one_mul]

omit [MeasurableSpace V] [BorelSpace V] in
theorem isCompact_facetCone
    (hk : IsCompact (halfspacePolyhedron v a)) (i : I) :
    IsCompact (facetCone v a c i) := by
  have hfc : IsCompact (volumeSupportedFacet v a i) :=
    hk.inter_right (isClosed_eq (v i).continuous_of_finiteDimensional continuous_const)
  have he : facetCone v a c i = (fun p : ℝ × V => (1-p.1) • c + p.1 • p.2) ''
      (Icc 0 1 ×ˢ volumeSupportedFacet v a i) := by
    ext x
    simp only [facetCone, mem_iUnion, segment_eq_image, mem_image]
    constructor
    · rintro ⟨y,hy,t,ht,rfl⟩
      exact ⟨(t,y), ⟨ht,hy⟩,rfl⟩
    · rintro ⟨⟨t,y⟩,⟨ht,hy⟩,rfl⟩
      exact ⟨y,hy,t,ht,rfl⟩
  rw [he]
  exact (isCompact_Icc.prod hfc).image (by fun_prop)

/-- The volume of a polyhedron is the sum of the volumes of its facet cones. -/
theorem polyhedron_volume_eq_sum_facetCones [Fintype I]
    (μ : Measure V) [μ.IsAddHaarMeasure] (hk : IsCompact (halfspacePolyhedron v a))
    (hc : ∀ i, v i c < a i) (hn : ∃ x ∈ halfspacePolyhedron v a, x ≠ c)
    (hdistinct : ∀ i j, i ≠ j → (a j-v j c) • v i - (a i-v i c) • v j ≠ 0) :
    μ (halfspacePolyhedron v a) = ∑ i, μ (facetCone v a c i) := by
  rw [eq_iUnion_facetCone hk.isBounded hc hn, measure_iUnion₀, tsum_fintype]
  · intro i j hij
    exact facetCone_inter_measure_zero μ (hc i) (hc j) (hdistinct i j hij)
  · intro i
    exact (isCompact_facetCone (c := c) hk i).isClosed.measurableSet.nullMeasurableSet

#print axioms polyhedron_volume_eq_sum_facetCones
/-- The nonduplication premise can be expressed geometrically as distinct facets,
rather than as an algebraic condition on selected normals. -/
theorem polyhedron_volume_eq_sum_of_distinct_facets [Fintype I]
    (μ : Measure V) [μ.IsAddHaarMeasure] (hk : IsCompact (halfspacePolyhedron v a))
    (hc : ∀ i, v i c < a i) (hn : ∃ x ∈ halfspacePolyhedron v a, x ≠ c)
    (hfac : Function.Injective (volumeSupportedFacet v a)) :
    μ (halfspacePolyhedron v a) = ∑ i, μ (facetCone v a c i) := by
  apply polyhedron_volume_eq_sum_facetCones μ hk hc hn
  intro i j hij he
  apply hij (hfac ?_)
  ext x
  have hh (k : I) : 0 < a k - v k c := sub_pos.mpr (hc k)
  have heval (x : V) :
      (a j-v j c) * v i x = (a i-v i c) * v j x := by
    have H := DFunLike.congr_fun he x
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at H
    exact sub_eq_zero.mp H
  have Hb : (a j-v j c) * a i = (a i-v i c) * a j := by
    nlinarith [heval c]
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    have Hx := heval x
    rw [hx.2, Hb] at Hx
    exact (mul_left_cancel₀ (hh i).ne' Hx).symm
  · intro hx
    refine ⟨hx.1, ?_⟩
    have Hx := heval x
    rw [hx.2, ← Hb] at Hx
    exact mul_left_cancel₀ (hh j).ne' Hx

#print axioms polyhedron_volume_eq_sum_of_distinct_facets

end Measure

#print axioms ray_increases_of_bounded
#print axioms facetCone_inter_measure_zero
#print axioms mem_some_facetCone
#print axioms facetCone_inter_relation
end KiwiLean.Wave1_1

