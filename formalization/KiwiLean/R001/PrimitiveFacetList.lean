import KiwiLean.R001.PrimitiveRows
import KiwiLean.R001.RayIntervals
import KiwiLean.Wave3_7RationalGraft
import KiwiLean.Nill.Wave1_1FaceGrading
import KiwiLean.Nill.Wave1_1ActiveFaces
import Mathlib.Data.Rat.Lemmas
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! Primitive facet coordinates of an arbitrary full-dimensional rational
vertex hull, compatible with the signed radial and lattice-slice APIs. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set
noncomputable section

theorem rationalPolytope_halfspaces {J : Type*} [Fintype J] {P : Set (J → ℝ)}
    (hP : IsRationalPolytope P) : RationalHalfspaces P := by
  classical
  obtain ⟨V,rfl⟩ := hP
  let e := Fintype.equivFin V
  have he : rationalPoint '' (V : Set (J → ℚ)) =
      Set.range (fun i ↦ rationalPoint ((e.symm i).val)) := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨e ⟨v,hv⟩,by simp⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,(e.symm i).property,rfl⟩
  rw [he]
  exact rationalHull_hasHalfspaces _ (fun i ↦ (e.symm i).val)

theorem exposed_rational_face {J : Type*} [Fintype J] {P F : Set (J → ℝ)}
    (hP : IsRationalPolytope P) (hF : IsExposed ℝ P F) :
    IsRationalPolytope F := by
  classical
  obtain rfl | hn := F.eq_empty_or_nonempty
  · exact ⟨∅,by simp⟩
  obtain ⟨l,b,hb,hFL⟩ := KiwiLean.Wave1_1.exposed_normal_form hF hn
  obtain ⟨V,hV⟩ := hP
  refine ⟨V.filter (fun v ↦ l (rationalPoint v) = b),?_⟩
  rw [hFL,hV]
  change convexHull ℝ (rationalPoint '' (V : Set (J → ℚ))) ∩ {x | l.toLinearMap x = b} =
    convexHull ℝ (rationalPoint '' ((V.filter (fun v ↦ l (rationalPoint v) = b)) : Set (J → ℚ)))
  rw [← KiwiLean.Wave1_1.convexHull_exposed_eq _ l.toLinearMap b
    (by intro x hx; exact hb x (hV.symm ▸ subset_convexHull ℝ _ hx))]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨v,hv,rfl⟩,ht⟩
    exact ⟨v,Finset.mem_filter.mpr ⟨hv,ht⟩,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨⟨v,(Finset.mem_filter.mp hv).1,rfl⟩,(Finset.mem_filter.mp hv).2⟩

/-- Each listed support face is a full hyperplane section, and each
normal is primitive in the integer lattice. -/
structure PrimitiveFacetList {J : Type*} [Fintype J] (P : Set (J → ℝ)) where
  size : ℕ
  row : Fin size → (J → ℤ) →ₗ[ℤ] ℤ
  height : Fin size → ℚ
  surjective_row : ∀ i, Function.Surjective (row i)
  membership : P = inequalityBody (fun i ↦ realHeight (row i)) (fun i ↦ (height i:ℝ))
  span_face : ∀ i, ∃ x ∈ P, realHeight (row i) x = (height i:ℝ) ∧
    affineSpan ℝ {y | y ∈ P ∧ realHeight (row i) y = (height i:ℝ)} =
      AffineSubspace.mk' x (realHeight (row i)).ker
  different_faces : ∀ i j, i ≠ j →
    {x | x ∈ P ∧ realHeight (row i) x = (height i:ℝ)} ≠
      {x | x ∈ P ∧ realHeight (row j) x = (height j:ℝ)}

theorem primitive_facet_list_exists {J : Type*} [Fintype J] {P : Set (J → ℝ)}
    (hP : IsRationalPolytope P) (hI : (interior P).Nonempty) :
    Nonempty (PrimitiveFacetList P) := by
  classical
  obtain ⟨m,A,b,hm,hs⟩ := (rationalPolytope_halfspaces hP).spanning_faces hI
  have hnonzero (i : Fin m) : halfspaceRow (A i) ≠ 0 := by
    obtain ⟨_,_,hh,_,_⟩ := hs i
    exact hh
  choose s a hpos hsurj hscale using fun i ↦ primitive_rational_row (A i) (hnonzero i)
  have heq (i : Fin m) (x : J → ℝ) :
      realHeight (a i) x = ((s i * b i:ℚ):ℝ) ↔ halfspaceRow (A i) x = (b i:ℝ) := by
    rw [hscale,Rat.cast_mul]
    exact mul_right_inj' (by exact_mod_cast (hpos i).ne')
  refine ⟨⟨m,a,fun i ↦ s i*b i,hsurj,?_,?_,?_⟩⟩
  · ext x
    rw [hm]
    change (∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) ↔
      (∀ i, realHeight (a i) x ≤ ((s i*b i:ℚ):ℝ))
    apply forall_congr'
    intro i
    rw [← halfspaceRow_apply,hscale,Rat.cast_mul]
    exact (mul_le_mul_iff_right₀ (by exact_mod_cast hpos i)).symm
  · intro i
    obtain ⟨x,hx,_,ht,hspan,_⟩ := hs i
    refine ⟨x,hx,(heq i x).mpr ht,?_⟩
    have hker : (realHeight (a i)).ker = (halfspaceRow (A i)).ker := by
      ext y
      simp only [LinearMap.mem_ker,hscale]
      have hn : (s i:ℝ) ≠ 0 := by exact_mod_cast (hpos i).ne'
      simp [hn]
    simp only [heq,hker,hspan]
  · intro i j hij he
    obtain ⟨x,hx,_,hxi,_,hxx⟩ := hs i
    have hm : x ∈ {y | y ∈ P ∧ realHeight (a i) y = ((s i*b i:ℚ):ℝ)} :=
      ⟨hx,(heq i x).mpr hxi⟩
    rw [he] at hm
    exact (hxx j hij.symm).ne ((heq j x).mp hm.2)


theorem realHeight_cast_int {J : Type*} [Fintype J] (f : (J → ℤ) →ₗ[ℤ] ℤ)
    (hf : Function.Surjective f) (z : J → ℤ) : realHeight f (castPoint z) = (f z:ℝ) := by
  obtain ⟨d,e,he,hR⟩ := primitive_real_coordinates f hf
  unfold castPoint
  rw [← hR,extendIntegralEquiv_int]
  change (e z none:ℝ) = _
  rw [he]

theorem rat_nat_mul_int_iff (h : ℚ) (k : ℕ) (hk : 0 < k) :
    (∃ z : ℤ, (k:ℚ)*h = (z:ℚ)) ↔ h.den ∣ k := by
  constructor
  · rintro ⟨z,hz⟩
    have hh : h = Rat.divInt z (k:ℤ) := by
      rw [Rat.divInt_eq_div,Int.cast_natCast,eq_div_iff (by exact_mod_cast hk.ne')]
      exact (mul_comm h _).trans hz
    exact Int.natCast_dvd_natCast.mp (hh ▸ Rat.den_dvd z (k:ℤ))
  · rintro ⟨t,rfl⟩
    refine ⟨(t:ℤ)*h.num,?_⟩
    have he : (h.num:ℚ) = h*(h.den:ℚ) :=
      (div_eq_iff (by exact_mod_cast h.den_pos.ne')).mp h.num_div_den
    rw [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,he]
    ring

namespace PrimitiveFacetList

variable {J : Type*} [Fintype J] {P : Set (J → ℝ)} (L : PrimitiveFacetList P)

def facet (i : Fin L.size) : Set (J → ℝ) :=
  {x | x ∈ P ∧ realHeight (L.row i) x = (L.height i:ℝ)}

theorem facet_nonempty (i : Fin L.size) : (L.facet i).Nonempty := by
  obtain ⟨x,hx,he,_⟩ := L.span_face i
  exact ⟨x,hx,he⟩

theorem row_height_nonzero (i : Fin L.size) : realHeight (L.row i) ≠ 0 := by
  intro hn
  obtain ⟨z,hz⟩ := L.surjective_row i 1
  have H := realHeight_cast_int (L.row i) (L.surjective_row i) z
  rw [hn,hz,LinearMap.zero_apply,Int.cast_one] at H
  exact zero_ne_one H

theorem facet_exposed (i : Fin L.size) : IsExposed ℝ P (L.facet i) := by
  intro h
  obtain ⟨x,hx,he⟩ := h
  let f := (realHeight (L.row i)).toContinuousLinearMap
  have hB (y) (hy : y ∈ P) : f y ≤ (L.height i:ℝ) :=
    (L.membership ▸ hy) i
  refine ⟨f,?_⟩
  ext y
  constructor
  · intro hy
    refine ⟨hy.1,fun v hv ↦ (hB v hv).trans_eq ?_⟩
    exact hy.2.symm
  · rintro ⟨hy,hmax⟩
    refine ⟨hy,(hB y hy).antisymm ?_⟩
    exact (hmax x hx).trans_eq' he

theorem facet_finrank (i : Fin L.size) :
    Module.finrank ℝ (affineSpan ℝ (L.facet i)).direction + 1 = Fintype.card J := by
  obtain ⟨x,_,_,h⟩ := L.span_face i
  change affineSpan ℝ (L.facet i) = _ at h
  rw [h,AffineSubspace.direction_mk',Module.Dual.finrank_ker_add_one_of_ne_zero
    (L.row_height_nonzero i),Module.finrank_pi]

/-- At every positive dilation the affine span of a facet has a lattice
point exactly when its primitive support height at that dilation is integral. -/
theorem facet_dilated_span_lattice (i : Fin L.size) (k : ℕ) (hk : 0 < k) :
    (∃ z : J → ℤ, castPoint z ∈ affineSpan ℝ ((fun x ↦ (k:ℝ) • x) '' L.facet i)) ↔
      ∃ z : ℤ, (k:ℚ)*L.height i = (z:ℚ) := by
  let f := realHeight (L.row i)
  obtain ⟨x,_,hx,h⟩ := L.span_face i
  change affineSpan ℝ (L.facet i) = AffineSubspace.mk' x f.ker at h
  have hk' : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  let g : (J → ℝ) →ᵃ[ℝ] (J → ℝ) := ((k:ℝ) • LinearMap.id).toAffineMap
  have hspan (y : J → ℝ) :
      y ∈ affineSpan ℝ ((fun x ↦ (k:ℝ) • x) '' L.facet i) ↔
        f y = (k:ℝ)*(L.height i:ℝ) := by
    change y ∈ affineSpan ℝ (g '' L.facet i) ↔ _
    rw [← AffineSubspace.map_span,h]
    constructor
    · rintro ⟨v,hv,rfl⟩
      change v ∈ AffineSubspace.mk' x f.ker at hv
      rw [AffineSubspace.mem_mk',LinearMap.mem_ker,vsub_eq_sub,map_sub,sub_eq_zero] at hv
      change f ((k:ℝ) • v) = _
      rw [map_smul,smul_eq_mul,hv]
      exact congrArg ((k:ℝ) * ·) hx
    · intro hy
      refine ⟨(k:ℝ)⁻¹ • y,?_ ,?_⟩
      · change (k:ℝ)⁻¹ • y ∈ AffineSubspace.mk' x f.ker
        rw [AffineSubspace.mem_mk',LinearMap.mem_ker,vsub_eq_sub,map_sub,sub_eq_zero,
          map_smul,smul_eq_mul,hy,← mul_assoc,inv_mul_cancel₀ hk',one_mul]
        exact hx.symm
      · change (k:ℝ) • ((k:ℝ)⁻¹ • y) = y
        rw [smul_smul,mul_inv_cancel₀ hk',one_smul]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨L.row i z,?_⟩
    have hh := (hspan _).mp hz
    change realHeight (L.row i) (castPoint z) = _ at hh
    rw [realHeight_cast_int _ (L.surjective_row i)] at hh
    exact_mod_cast hh.symm
  · rintro ⟨v,hv⟩
    obtain ⟨z,hz⟩ := L.surjective_row i v
    refine ⟨z,(hspan _).mpr ?_⟩
    change realHeight (L.row i) (castPoint z) = _
    rw [realHeight_cast_int _ (L.surjective_row i),hz]
    exact_mod_cast hv.symm

/-- Every codimension-one exposed face is one of the listed supporting
sections; no incidence or generic-position assumption is used. -/
theorem facet_complete (hI : (interior P).Nonempty) {G : Set (J → ℝ)}
    (hG : IsExposed ℝ P G) (hn : G.Nonempty)
    (hd : Module.finrank ℝ (affineSpan ℝ G).direction + 1 = Fintype.card J) :
    ∃ i, G = L.facet i := by
  classical
  let a (i : Fin L.size) := realHeight (L.row i)
  let b (i : Fin L.size) : ℝ := L.height i
  have hP (x : J → ℝ) : x ∈ P ↔ ∀ i, a i x ≤ b i := by
    exact Set.ext_iff.mp L.membership x
  have hPC : Convex ℝ P := by
    rw [show P = ⋂ i, {x | a i x ≤ b i} by ext x; simpa only [mem_iInter,mem_ofPred_eq] using hP x]
    exact convex_iInter fun i ↦ convex_halfSpace_le (a i).isLinear _
  obtain ⟨y,hy,hyT⟩ := KiwiLean.Wave1_1.exists_exactly_tight_point a b (hG.convex hPC) hn
      (fun z hz ↦ (hP z).mp (hG.subset hz)) Finset.univ
  have hneq : G ≠ P := by
    intro he
    rw [he,hPC.interior_nonempty_iff_affineSpan_eq_top.mp hI,AffineSubspace.direction_top,
      finrank_top,Module.finrank_pi] at hd
    omega
  have hbound : ∃ i, a i y = b i := by
    by_contra! h
    obtain ⟨g,c,hc,hG'⟩ := KiwiLean.Wave1_1.exposed_normal_form hG hn
    rw [hG'] at hy
    obtain ⟨hyP,hyC⟩ : y ∈ P ∧ g y = c := hy
    apply hneq
    apply hG.subset.antisymm
    intro z hz
    let V : Set ℝ := ⋂ i : Fin L.size, {t : ℝ | a i y + t*a i (y-z) < b i}
    have hV : IsOpen V := isOpen_iInter_of_finite fun j ↦ isOpen_lt
      (continuous_const.add (continuous_id.mul continuous_const)) continuous_const
    have hzero : (0:ℝ) ∈ V := Set.mem_iInter.mpr fun i ↦ by
      simpa using lt_of_le_of_ne ((hP y).mp hyP i) (h i)
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hzero)
    let t := ε/2
    have ht : 0 < t := half_pos hε
    have htV : t ∈ V := hball (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
      exact half_lt_self hε)
    have hty : y + t • (y-z) ∈ P := (hP _).mpr fun i ↦ by
      have hh := Set.mem_iInter.mp htV i
      change a i y + t*a i (y-z) < b i at hh
      simpa [map_add,map_smul,smul_eq_mul] using hh.le
    have hw := hc _ hty
    rw [map_add,map_smul,smul_eq_mul,map_sub,hyC] at hw
    have hzge : c ≤ g z := by
      by_contra! hlt
      linarith only [hw,mul_pos ht (sub_pos.mpr hlt)]
    rw [hG']
    exact ⟨hz,(hc z hz).antisymm hzge⟩
  obtain ⟨i,hi⟩ := hbound
  have hGF : G ⊆ L.facet i := fun z hz ↦
    ⟨hG.subset hz,hyT i (Finset.mem_univ _) hi z hz⟩
  refine ⟨i,?_⟩
  by_contra hne
  have hh := KiwiLean.Wave1_1.exposed_face_dimension_lt
    (hG.mono (L.facet_exposed i).subset hGF) hn hne
  rw [← direction_affineSpan,← direction_affineSpan] at hh
  have hi' := L.facet_finrank i
  omega

/-- The least common multiple of the primitive facet heights' denominators
is the exact codimension-one lattice index. -/
theorem facet_index_iff (hI : (interior P).Nonempty) (d k : ℕ)
    (hd : Fintype.card J = d+1) (hk : 0 < k) :
    (∀ G : Set (J → ℝ), IsExposed ℝ P G → G.Nonempty →
      Module.finrank ℝ (affineSpan ℝ G).direction = d →
      ∃ z : J → ℤ, castPoint z ∈ affineSpan ℝ ((fun x ↦ (k:ℝ) • x) '' G)) ↔
      (Finset.univ.lcm fun i ↦ (L.height i).den) ∣ k := by
  rw [Finset.lcm_dvd_iff]
  constructor
  · intro h i _
    have hi := L.facet_finrank i
    have hdim : Module.finrank ℝ (affineSpan ℝ (L.facet i)).direction = d := by omega
    exact (rat_nat_mul_int_iff _ _ hk).mp <| (L.facet_dilated_span_lattice i k hk).mp
      (h _ (L.facet_exposed i) (L.facet_nonempty i) hdim)
  · intro h G hG hn hdim
    obtain ⟨i,rfl⟩ := L.facet_complete hI hG hn (by omega)
    exact (L.facet_dilated_span_lattice i k hk).mpr <|
      (rat_nat_mul_int_iff _ _ hk).mpr (h i (Finset.mem_univ _))

end PrimitiveFacetList

#print axioms PrimitiveFacetList.facet_index_iff
#print axioms PrimitiveFacetList.facet_exposed
#print axioms PrimitiveFacetList.facet_dilated_span_lattice
#print axioms primitive_facet_list_exists
#print axioms exposed_rational_face
end
end KiwiLean.R001
