import KiwiLean.Nill.Wave1_1FaceRank
import KiwiLean.Nill.Wave1_1SupportRotation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Convex.Hull

open Set
namespace KiwiLean.Wave1_1

private theorem bound_on_hull {E I : Type*} [AddCommGroup E] [Module ℝ E]
    (v : I → E) (l : E →ₗ[ℝ] ℝ) (a : E)
    (h : ∀ i, l (v i - a) ≤ 0) :
    ∀ x ∈ convexHull ℝ (range v), l (x-a) ≤ 0 := by
  have hs : range v ⊆ {x | l x ≤ l a} := by
    rintro _ ⟨i,rfl⟩
    change l (v i) ≤ l a
    simpa only [map_sub, sub_nonpos] using h i
  intro x hx
  have hm : l x ≤ l a := convexHull_min hs (convex_halfSpace_le l.isLinear (l a)) hx
  simpa only [map_sub, sub_nonpos] using hm

/-- If an exposed nonempty face is at least two dimensions below a finite
convex hull, rotating its supporting hyperplane toward another vertex
produces a strictly intermediate exposed face. -/
theorem exists_exposed_of_dimension_gap
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype I] (v : I → E) {F : Set E}
    (hF : IsExposed ℝ (convexHull ℝ (range v)) F) (hn : F.Nonempty)
    (hd : Module.finrank ℝ (vectorSpan ℝ F) + 1 <
      Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (range v)))) :
    ∃ G : Set E, IsExposed ℝ (convexHull ℝ (range v)) G ∧
      F ⊂ G ∧ G ⊂ convexHull ℝ (range v) := by
  classical
  let P := convexHull ℝ (range v)
  obtain ⟨a,ha⟩ := hn
  obtain ⟨f,hEq⟩ := hF ⟨a,ha⟩
  have haP : a ∈ P := hF.subset ha
  have hfmax : ∀ x ∈ P, f x ≤ f a := by
    rw [hEq] at ha
    exact ha.2
  have memF (x : E) : x ∈ F ↔ x ∈ P ∧ f (x-a) = 0 := by
    rw [hEq]
    change (x ∈ P ∧ (∀ y ∈ P, f y ≤ f x)) ↔ x ∈ P ∧ f (x-a)=0
    rw [map_sub, sub_eq_zero]
    exact ⟨fun ⟨hx,h⟩ => ⟨hx,(hfmax x hx).antisymm (h a haP)⟩,
      fun ⟨hx,h⟩ => ⟨hx,fun y hy => (hfmax y hy).trans_eq h.symm⟩⟩
  let A := vectorSpan ℝ F
  let B := vectorSpan ℝ P
  let L := f.toLinearMap
  have hA : A ≤ L.ker := by
    change vectorSpan ℝ F ≤ L.ker
    rw [vectorSpan_eq_span_vsub_set_right ℝ ha]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (memF x).mp hx |>.2
  have hvP (i : I) : v i ∈ P := subset_convexHull ℝ _ ⟨i,rfl⟩
  have hf (i : I) : L (v i - a) ≤ 0 := by
    simp only [L,ContinuousLinearMap.coe_coe,map_sub,sub_nonpos]
    exact hfmax _ (hvP i)
  have hFP : F ≠ P := by intro H; change Module.finrank ℝ (vectorSpan ℝ F) + 1 < Module.finrank ℝ (vectorSpan ℝ P) at hd; rw [H] at hd; omega
  have hsome : ∃ j, L (v j-a) < 0 := by
    by_contra! hn'
    have hz := bound_on_hull v (-L) a (fun i => by simpa only [LinearMap.neg_apply, neg_nonpos] using hn' i)
    apply hFP
    apply hF.subset.antisymm
    intro x hx
    exact (memF x).mpr ⟨hx, le_antisymm
      (by simpa only [L,ContinuousLinearMap.coe_coe,map_sub,sub_nonpos] using hfmax x hx)
      (by simpa only [L,LinearMap.neg_apply,neg_nonpos,ContinuousLinearMap.coe_coe] using hz x hx)⟩
  obtain ⟨j,hj⟩ := hsome
  let z := v j-a
  let U := A ⊔ Submodule.span ℝ {z}
  have hzA : z ∉ A := fun hz => hj.ne (hA hz)
  have hU : Module.finrank ℝ U = Module.finrank ℝ A + 1 :=
    Submodule.finrank_sup_span_singleton hzA
  have hnot : ¬ B ≤ U := fun h => (not_le_of_gt (hU ▸ hd)) (Submodule.finrank_mono h)
  obtain ⟨y,hy,hyU⟩ : ∃ y ∈ B, y ∉ U := by
    simpa only [IsConcreteLE.not_le_iff_exists] using hnot
  obtain ⟨g,hgy,hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hyU inferInstance
  have hgU (x : E) (hx : x ∈ U) : g x = 0 := by
    have hc : g x ∈ U.map g := ⟨x,hx,rfl⟩
    rwa [hm,Submodule.mem_bot] at hc
  have hspan : B = Submodule.span ℝ (range (fun i => v i-a)) := by
    change vectorSpan ℝ P = _
    rw [vectorSpan_eq_span_vsub_set_right ℝ haP]
    let T : E →ᵃ[ℝ] E := (LinearMap.id : E →ₗ[ℝ] E).toAffineMap + AffineMap.const ℝ E (-a)
    have ht (x : E) : T x = x-a := by change x + -a = x-a; exact (sub_eq_add_neg _ _).symm
    have he : (fun x => x-a) '' P = convexHull ℝ (range (fun i => v i-a)) := by
      change (fun x => x-a) '' convexHull ℝ (range v) = _
      simp_rw [← ht]
      rw [T.image_convexHull, ← range_comp]
      rfl
    rw [show ((· -ᵥ a) '' P) = (fun x => x-a) '' P by rfl, he]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      exact convexHull_min Submodule.subset_span (Submodule.convex _)
    · exact Submodule.span_mono (subset_convexHull ℝ _)
  have hsomeG : ∃ i, g (v i-a) ≠ 0 := by
    by_contra! H
    have hk : B ≤ g.ker := by
      rw [hspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact H i
    exact hgy (hk hy)
  obtain ⟨i,hi⟩ := hsomeG
  let g' : E →ₗ[ℝ] ℝ := (g (v i-a))⁻¹ • g
  have hg' (x : E) (hx : x ∈ U) : g' x = 0 := by
    simp [g',hgU x hx]
  have hpos : 0 < g' (v i-a) := by change 0 < (g (v i-a))⁻¹ * g (v i-a); rw [inv_mul_cancel₀ hi]; norm_num
  have hgF (x : E) (hx : x ∈ F) : g' (x-a) = 0 :=
    hg' _ ((show A ≤ U from le_sup_left) (vsub_mem_vectorSpan ℝ hx ha))
  have hz : g' z = 0 := hg' _ ((show Submodule.span ℝ {z} ≤ U from le_sup_right) (Submodule.subset_span (Set.mem_singleton z)))
  obtain ⟨t,_,hb,_,⟨k,hk,hkt⟩,⟨m,hm'⟩⟩ :=
    support_rotation_first_contact (fun i => L (v i-a)) (fun i => g' (v i-a))
      hf (fun i h => hgF _ ((memF _).mpr ⟨hvP i,h⟩)) ⟨i,hpos⟩
      (fun t => ⟨j,by change L z + t*g' z ≠ 0; simpa only [hz,mul_zero,add_zero] using hj.ne⟩)
  let l : E →ₗ[ℝ] ℝ := L + t • g'
  let c := l.toContinuousLinearMap
  let G := c.toExposed P
  have hbound (x : E) (hx : x ∈ P) : l (x-a) ≤ 0 :=
    bound_on_hull v l a hb x hx
  have memG (x : E) : x ∈ G ↔ x ∈ P ∧ l (x-a) = 0 := by
    change (x ∈ P ∧ (∀ y ∈ P, l y ≤ l x)) ↔ x ∈ P ∧ l (x-a)=0
    rw [map_sub, sub_eq_zero]
    have hb' (y : E) (hy : y ∈ P) : l y ≤ l a := by
      simpa only [map_sub,sub_nonpos] using hbound y hy
    exact ⟨fun ⟨hx,h⟩ => ⟨hx,(hb' x hx).antisymm (h a haP)⟩,
      fun ⟨hx,h⟩ => ⟨hx,fun y hy => (hb' y hy).trans_eq h.symm⟩⟩
  have ho : IsExposed ℝ P G := ContinuousLinearMap.toExposed.isExposed
  refine ⟨G,ho,Set.ssubset_iff_subset_ne.mpr ⟨fun x hx => (memG x).mpr ⟨hF.subset hx,?_⟩, fun h => ?_⟩,
    Set.ssubset_iff_subset_ne.mpr ⟨ho.subset,fun h => ?_⟩⟩
  · change L (x-a) + t*g' (x-a) = 0
    rw [show L (x-a) = 0 from ((memF x).mp hx).2, hgF x hx, mul_zero,add_zero]
  · exact hk.ne ((memF _).mp (h ▸ (memG _).mpr ⟨hvP k,hkt⟩)).2
  · exact hm'.ne ((memG _).mp (h ▸ hvP m)).2

#print axioms exists_exposed_of_dimension_gap
end KiwiLean.Wave1_1
