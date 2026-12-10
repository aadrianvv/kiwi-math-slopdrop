import KiwiLean.Nill.Wave1_1StdLatticeLimits

open Set MeasureTheory
open scoped Pointwise Topology
namespace KiwiLean.Wave1_1

structure StandardLatticeModel (d : ℕ) (count : ℕ → ℕ) where
  vertices : Finset (Fin d → ℝ)
  nonempty : vertices.Nonempty
  fullSpan : vectorSpan ℝ (convexHull ℝ (vertices : Set (Fin d → ℝ))) = ⊤
  integral : ∀ x ∈ vertices, ∀ i, ∃ k : ℤ, x i = k
  counts : ∀ n, integerPiCount d (convexHull ℝ (vertices : Set (Fin d → ℝ))) n = count n

noncomputable def StandardLatticeModel.vol {d : ℕ} {count : ℕ → ℕ}
    (M : StandardLatticeModel d count) : ℝ :=
  volume.real (convexHull ℝ (M.vertices : Set (Fin d → ℝ)))

theorem StandardLatticeModel.vol_eq {d : ℕ} {count : ℕ → ℕ} (A B : StandardLatticeModel d count) :
    A.vol = B.vol := by
  have limit (M : StandardLatticeModel d count) :
      Filter.Tendsto (fun n : ℕ => (count n:ℝ)/(n:ℝ)^d) Filter.atTop (𝓝 M.vol) := by
    have : Nonempty M.vertices := M.nonempty.to_subtype
    have hr : range ((↑) : M.vertices → Fin d → ℝ) = M.vertices := by simp
    have H := integerPiCount_tendsto_volume (fun x : M.vertices => (x:Fin d → ℝ))
      (fun x => M.integral _ x.property) (hr ▸ M.fullSpan)
    rw [hr] at H
    simpa only [M.counts,StandardLatticeModel.vol] using H
  exact tendsto_nhds_unique (limit A) (limit B)

theorem coordinates_preserve_pi_count {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d : ℕ} (B : Module.Basis (Fin d) ℝ E) (P : Set E) (n : ℕ) :
    integerPiCount d (B.equivFun '' P) n =
      Nat.card {x : Submodule.span ℤ (range B) // (x:E) ∈ (n:ℝ) • P} := by
  classical
  let L := Submodule.span ℤ (range B)
  let M := Submodule.span ℤ (range (Pi.basisFun ℝ (Fin d)))
  have hL (x : E) : x ∈ L ↔ B.equivFun x ∈ M := by
    rw [B.mem_span_iff_repr_mem ℤ x,(Pi.basisFun ℝ _).mem_span_iff_repr_mem ℤ (B.equivFun x)]
    rfl
  let e := B.equivFun.toEquiv.subtypeEquiv hL
  have he (x : L) : (x:E) ∈ (n:ℝ) • P ↔ (e x : Fin d → ℝ) ∈ (n:ℝ) • (B.equivFun '' P) := by
    constructor
    · rintro ⟨y,hy,h⟩
      refine ⟨B.equivFun y,⟨y,hy,rfl⟩,?_⟩
      change (n:ℝ) • B.equivFun y = B.equivFun (x:E)
      change (n:ℝ) • y = (x:E) at h
      rw [← map_smul,h]
    · rintro ⟨_,⟨y,hy,rfl⟩,h⟩
      refine ⟨y,hy,B.equivFun.injective ?_⟩
      change (n:ℝ) • B.equivFun y = B.equivFun (x:E) at h
      rw [map_smul]
      exact h
  rw [← standard_relative_count_eq_integerPiCount]
  exact (Nat.card_congr (e.subtypeEquiv he)).symm

/-- The intrinsic affine lattice gives a standard model for any finite
nonempty lattice hull in its true dimension, with no change in counts. -/
theorem exists_standard_model_for_hull
    {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite I] [Fintype J] [Nonempty J] (A : Module.Basis I ℝ E) (v : J → E)
    (hA : ∀ j, v j ∈ Submodule.span ℤ (range A)) :
    Nonempty (StandardLatticeModel (Module.finrank ℝ (vectorSpan ℝ (range v)))
      (fun n => Nat.card {x : Submodule.span ℤ (range A) //
        (x:E) ∈ (n:ℝ) • convexHull ℝ (range v)})) := by
  classical
  let a := Classical.choice (inferInstance : Nonempty J)
  let W := faceDirection v a
  let u := faceShift v a
  have hd : W = vectorSpan ℝ (range v) := by
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ v a]
    rfl
  rw [← hd]
  have hu0 : u a = 0 := by ext; change v a - v a = 0; exact sub_self _
  have hu : vectorSpan ℝ (range u) = ⊤ := by
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ u a]
    simp only [vsub_eq_sub,hu0,sub_zero]
    apply (Submodule.map_injective_of_injective W.subtype_injective)
    rw [Submodule.map_span,Submodule.map_subtype_top]
    have he : W.subtype '' range u = range (fun i => v i - v a) := by
      ext x
      exact ⟨by rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i,rfl⟩,
        by rintro ⟨i,rfl⟩; exact ⟨u i,⟨i,rfl⟩,rfl⟩⟩
    rw [he]
    rfl
  obtain ⟨B,hBu,hBcnt⟩ := face_lattice_counts A v a hA
  let T := B.equivFun
  let S := Finset.univ.image (T ∘ u)
  have hS : (S : Set (Fin (Module.finrank ℝ W) → ℝ)) = T '' range u := by
    rw [Finset.coe_image,Finset.coe_univ,image_univ,range_comp]
  have hH : convexHull ℝ (S : Set (Fin (Module.finrank ℝ W) → ℝ)) =
      T '' convexHull ℝ (range u) := by
    rw [hS]
    exact (T.toLinearMap.image_convexHull (range u)).symm
  refine ⟨⟨S,Finset.univ_nonempty.image _,?_,?_,?_⟩⟩
  · rw [hS]
    have H := AffineMap.map_vectorSpan T.toLinearMap.toAffineMap (s := range u)
    change (vectorSpan ℝ (range u)).map T.toLinearMap = vectorSpan ℝ (T '' range u) at H
    rw [← direction_affineSpan,affineSpan_convexHull,direction_affineSpan,← H,hu,Submodule.map_top,LinearEquiv.range]
  · intro x hx i
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z,hz⟩ := (B.mem_span_iff_repr_mem ℤ _).mp (hBu j) i
    exact ⟨z,by change (B.repr (u j)) i = _; simpa [algebraMap_int_eq] using hz.symm⟩
  · intro n
    rw [hH,coordinates_preserve_pi_count B,hBcnt]

#print axioms exists_standard_model_for_hull
#print axioms StandardLatticeModel.vol_eq
end KiwiLean.Wave1_1
