import KiwiLean.Nill.Wave1_1PrimitiveFacet
import KiwiLean.Nill.Wave1_1FaceLattice
import KiwiLean.Nill.Wave1_1ActualToric

open Set
namespace KiwiLean.Wave1_1

variable {E I K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A normal to a hyperplane with a full integral basis admits a primitive
integral normalization, independent of the ambient coordinate system. -/
theorem primitive_normal_of_integral_kernel
    [Fintype K] (A : Module.Basis K ℝ E) (f : E →ₗ[ℝ] ℝ)
    (C : Module.Basis I ℝ f.ker)
    (hC : ∀ i, (C i:E) ∈ Submodule.span ℤ (range A))
    {z : E} (hz : z ∈ Submodule.span ℤ (range A)) (hfz : f z ≠ 0)
    [Fintype I] :
    ∃ (g : E →ₗ[ℝ] ℝ) (q : ℝ), 0 < q ∧ g = q • f ∧
      (∀ x ∈ Submodule.span ℤ (range A), ∃ k : ℤ, g x = k) ∧
      (∀ k : ℤ, ∃ x ∈ Submodule.span ℤ (range A), g x = k) := by
  classical
  let scale : E →ₗ[ℝ] ℝ := (f z)⁻¹ • f
  have hscale (x : E) : scale x * f z = f x := by
    change ((f z)⁻¹ * f x) * f z = f x
    calc
      _ = ((f z)⁻¹ * f z) * f x := by ring
      _ = _ := by rw [inv_mul_cancel₀ hfz,one_mul]
  let p : E →ₗ[ℝ] E := LinearMap.id - scale.smulRight z
  have hp (x : E) : p x = x-scale x • z := rfl
  have hker (x : E) : p x ∈ f.ker := by
    change f (p x) = 0
    rw [hp,map_sub,map_smul,smul_eq_mul,hscale,sub_self]
  let e : E ≃ₗ[ℝ] f.ker × ℝ :=
    { toFun := fun x => (⟨p x,hker x⟩,scale x)
      invFun := fun a => a.1.val + a.2 • z
      map_add' := fun x y => Prod.ext (Subtype.ext (map_add p x y)) (map_add scale x y)
      map_smul' := fun a x => Prod.ext (Subtype.ext (map_smul p a x)) (map_smul scale a x)
      left_inv := fun x => by change p x+scale x • z = x; rw [hp,sub_add_cancel]
      right_inv := by
        rintro ⟨⟨x,hx⟩,t⟩
        have hf : f x = 0 := hx
        have h : scale (x+t • z) = t := by
          change (f z)⁻¹ * f (x+t • z) = t
          rw [map_add,map_smul,smul_eq_mul,hf,zero_add]
          calc
            _ = ((f z)⁻¹ * f z) * t := by ring
            _ = _ := by rw [inv_mul_cancel₀ hfz,one_mul]
        exact Prod.ext (Subtype.ext (show p (x+t • z) = x by rw [hp,h,add_sub_cancel_right])) h }
  let B := (C.prod (Module.Basis.singleton (PUnit : Type) ℝ)).map e.symm
  let j : I ⊕ PUnit := Sum.inr PUnit.unit
  have hBi (i : I) : B (Sum.inl i) = C i := by
    change e.symm (C.prod (Module.Basis.singleton (PUnit : Type) ℝ) (Sum.inl i)) = _
    simp [e]
  have hBj : B j = z := by
    change e.symm (C.prod (Module.Basis.singleton (PUnit : Type) ℝ) j) = _
    simp [e,j]
  have hBL (i : I ⊕ PUnit) : B i ∈ Submodule.span ℤ (range A) := by
    rcases i with i | i
    · rw [hBi]; exact hC i
    · have hi : (Sum.inr i : I ⊕ PUnit) = j := by cases i; rfl
      rw [hi,hBj]; exact hz
  have hcard : Fintype.card (I ⊕ PUnit) = Fintype.card K :=
    (Module.finrank_eq_card_basis B).symm.trans (Module.finrank_eq_card_basis A)
  let Eidx := Fintype.equivOfCardEq hcard
  let B' := B.reindex Eidx
  have hB' (i : K) : B' i = B (Eidx.symm i) := by simp [B']
  refine primitive_normal_of_hyperplane_basis A B' (fun i => hB' i ▸ hBL _) (Eidx j) f
    (fun i hi => ?_) (by rw [hB',Equiv.symm_apply_apply,hBj]; exact hfz)
  rw [hB']
  have hne : Eidx.symm i ≠ j := fun H => hi (by rw [← H,Equiv.apply_symm_apply])
  rcases hh : Eidx.symm i with k | k
  · rw [hBi]; exact (C k).property
  · exfalso; exact hne (by rw [hh])

/-- Every facet of an actual lattice hull has a primitive integral outward
normal proportional to its given outward support. -/
theorem primitive_support_of_lattice_facet
    [Fintype K] [Finite I] (A : Module.Basis K ℝ E) (v : I → E)
    (hA : ∀ i, v i ∈ Submodule.span ℤ (range A))
    (f : E →ₗ[ℝ] ℝ) (c : ℝ)
    (hf : ∀ x ∈ convexHull ℝ (range v), f x ≤ c)
    (hn : (convexHull ℝ (range v) ∩ {x | f x=c}).Nonempty)
    (hr : Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (range v) ∩ {x | f x=c})) + 1 =
      Module.finrank ℝ E)
    (hspan : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤) :
    ∃ (g : E →ₗ[ℝ] ℝ) (q : ℝ), 0 < q ∧ g = q • f ∧
      (∀ x ∈ Submodule.span ℤ (range A), ∃ k : ℤ, g x = k) ∧
      (∀ k : ℤ, ∃ x ∈ Submodule.span ℤ (range A), g x = k) := by
  classical
  let P := convexHull ℝ (range v)
  let F := P ∩ {x | f x=c}
  let J := {i : I // f (v i) = c}
  let w (i : J) := v i
  have he : range w = range v ∩ {x | f x=c} := by
    ext x
    exact ⟨by rintro ⟨⟨i,hi⟩,rfl⟩; exact ⟨⟨i,rfl⟩,hi⟩,
      by rintro ⟨⟨i,rfl⟩,hi⟩; exact ⟨⟨i,hi⟩,rfl⟩⟩
  have hF : convexHull ℝ (range w) = F := by
    rw [he]
    exact convexHull_exposed_eq (range v) f c (fun i hi => hf i (subset_convexHull ℝ _ hi))
  obtain ⟨a⟩ : Nonempty J := by
    by_contra! hJ
    change F.Nonempty at hn
    rw [← hF,range_eq_empty,convexHull_empty] at hn
    exact not_nonempty_empty hn
  have hV : ∃ i, f (v i)<c := by
    by_contra! HH
    have HH' : P ⊆ {x | c ≤ f x} := convexHull_min (by rintro _ ⟨i,rfl⟩; exact HH i)
      (convex_halfSpace_ge f.isLinear c)
    have he' : F=P := inter_eq_left.mpr (fun x hx => (hf _ hx).antisymm (HH' hx))
    change Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ E at hr
    rw [he',show vectorSpan ℝ P = ⊤ from hspan,finrank_top] at hr
    omega
  obtain ⟨i,hi⟩ := hV
  let z := v i-w a
  have hfz : f z ≠ 0 := by
    change f (v i - w a) ≠ 0
    rw [map_sub,show f (w a)=c from a.property]
    exact (sub_neg.mpr hi).ne
  let U := faceDirection w a
  have hu : U = vectorSpan ℝ F := by
    rw [← hF,← direction_affineSpan,affineSpan_convexHull,
      direction_affineSpan,vectorSpan_range_eq_span_range_vsub_right ℝ w a]
    rfl
  have hsub : U ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change f (w j-w a) = 0
    rw [map_sub,show f (w j)=c from j.property,show f (w a)=c from a.property,sub_self]
  have hR : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro r _
    exact ⟨(r/f z) • z,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hfz]⟩
  have hd := f.finrank_range_add_finrank_ker
  rw [hR,finrank_top,Module.finrank_self] at hd
  have hUK : U = f.ker := by
    apply le_antisymm hsub
    by_contra h
    have H := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hsub h)
    change Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ E at hr
    rw [hu] at H
    omega
  obtain ⟨B,hB⟩ := face_lattice_basis A w a (fun j => hA j)
  have hBL (j : Fin (Module.finrank ℝ U)) : (B j:E) ∈ Submodule.span ℤ (range A) := by
    have H := (hB (B j)).mp (Submodule.subset_span ⟨j,rfl⟩)
    have H' := (Submodule.span ℤ (range A)).sub_mem H (show w a ∈ Submodule.span ℤ (range A) from hA a)
    simpa only [add_sub_cancel_right] using H'
  let C := B.map (LinearEquiv.ofEq _ _ hUK)
  exact primitive_normal_of_integral_kernel A f C hBL
    ((Submodule.span ℤ (range A)).sub_mem (hA i) (hA a)) hfz

#print axioms primitive_support_of_lattice_facet
end KiwiLean.Wave1_1
