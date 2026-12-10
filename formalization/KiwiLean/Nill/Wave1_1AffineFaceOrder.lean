import KiwiLean.Nill.Wave1_1StandardFaceChart

open Set
namespace KiwiLean.Wave1_1

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem affine_injective_of_linear_injective (T : V →ᵃ[ℝ] E) (ht : Function.Injective T.linear) :
    Function.Injective T := by
  intro x y h
  have he (z : V) : T z = T.linear z + T 0 := by
    simpa only [vadd_eq_add,add_zero] using T.map_vadd (0 : V) z
  rw [he x,he y,add_left_inj] at h
  exact ht h

/-- An injective affine chart transports the exposed-face relation
in both directions. Functionals extend across the affine span by a
left inverse of the chart's linear part. -/
theorem affine_image_isExposed_iff (T : V →ᵃ[ℝ] E) (ht : Function.Injective T.linear)
    {P F : Set V} :
    IsExposed ℝ (T '' P) (T '' F) ↔ IsExposed ℝ P F := by
  have hT := affine_injective_of_linear_injective T ht
  have T0 (z : V) : T z = T.linear z + T 0 := by
    simpa only [vadd_eq_add,add_zero] using T.map_vadd (0 : V) z
  constructor
  · intro hF hn
    obtain ⟨f,he⟩ := hF (hn.image T)
    let g : V →ₗ[ℝ] ℝ := f.toLinearMap.comp T.linear
    refine ⟨g.toContinuousLinearMap,?_⟩
    have comp (z : V) : f (T z) = g z + f (T 0) := by rw [T0 z,map_add]; rfl
    ext x
    have Hi (S : Set V) (y : V) : T y ∈ T '' S ↔ y ∈ S := by
      constructor
      · rintro ⟨z,hz,hzy⟩
        rwa [hT hzy] at hz
      · exact fun hy => ⟨y,hy,rfl⟩
    have H := Hi F x
    have HP := Hi P x
    rw [he] at H
    constructor
    · intro hx
      have hh := H.mpr hx
      refine ⟨HP.mp hh.1,fun y hy => ?_⟩
      have hz := hh.2 (T y) ((Hi P y).mpr hy)
      rw [comp y,comp x,add_le_add_iff_right] at hz
      exact hz
    · rintro ⟨hx,hmax⟩
      apply H.mp
      refine ⟨HP.mpr hx,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      rw [comp y,comp x,add_le_add_iff_right]
      exact hmax y hy
  · intro hF hn
    obtain ⟨_,x,hx,_⟩ := hn
    obtain ⟨f,he⟩ := hF ⟨x,hx⟩
    obtain ⟨R,hR⟩ := T.linear.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ht)
    let g : E →ₗ[ℝ] ℝ := f.toLinearMap.comp R
    have comp (z : V) : g (T z) = f z + g (T 0) := by
      rw [T0 z,map_add]
      have H : R (T.linear z) = z := DFunLike.congr_fun hR z
      change f (R (T.linear z)) + g (T 0) = _
      rw [H]
    refine ⟨g.toContinuousLinearMap,?_⟩
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have H : x ∈ P ∧ ∀ y ∈ P, f y ≤ f x := by rwa [he] at hx
      refine ⟨⟨x,H.1,rfl⟩,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      change g (T y) ≤ g (T x)
      rw [comp y,comp x,add_le_add_iff_right]
      exact H.2 y hy
    · rintro ⟨⟨x,hx,rfl⟩,hmax⟩
      refine ⟨x,?_ ,rfl⟩
      rw [he]
      exact ⟨hx,fun y hy => by
        have H : g (T y) ≤ g (T x) := hmax _ ⟨y,hy,rfl⟩
        rwa [comp y,comp x,add_le_add_iff_right] at H⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem affine_image_face_rank (T : V →ᵃ[ℝ] E) (ht : Function.Injective T.linear) (F : Set V) :
    exposedFaceRank (T '' F) = exposedFaceRank F := by
  classical
  obtain rfl | hn := F.eq_empty_or_nonempty
  · simp [exposedFaceRank]
  · simp only [exposedFaceRank,ite_eq_left hn,ite_eq_left (hn.image T),Nat.add_right_cancel_iff]
    rw [← AffineMap.map_vectorSpan T]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective T.linear ht (vectorSpan ℝ F)).symm

#print axioms affine_image_isExposed_iff
#print axioms affine_image_face_rank
end KiwiLean.Wave1_1
