import KiwiLean.R001.PrimitivePyramids
import KiwiLean.R001.ExactIndices

/-! Transport of affine lattice witnesses in the lower-dimensional charts. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set
noncomputable section

variable {J K : Type*}

/-- The horizontal coordinates have scale a and the vertical coordinate
is held at b. In particular embedBase h has both parameters h. -/
def heightGraph (b a : ℝ) : (K → ℝ) →ᵃ[ℝ] (Option K → ℝ) where
  toFun x o := o.elim b (fun j ↦ a*x j)
  linear := LinearMap.pi (fun o ↦ o.elim 0 (fun j ↦ a • LinearMap.proj j))
  map_vadd' := by
    intro x v
    funext o
    cases o <;> simp [vadd_eq_add,mul_add]

@[simp] theorem heightGraph_none (b a : ℝ) (x : K → ℝ) :
    heightGraph b a x none = b := rfl
@[simp] theorem heightGraph_some (b a : ℝ) (x : K → ℝ) (j : K) :
    heightGraph b a x (some j) = a*x j := rfl

theorem heightGraph_eq_embedBase (h : ℝ) (x : K → ℝ) :
    heightGraph h h x = embedBase h x := rfl

theorem scale_chart_image [Fintype J] [Fintype K] (e : (J → ℤ) ≃ₗ[ℤ] Option K → ℤ)
    (F : Set (J → ℝ)) (Q : Set (K → ℝ)) (b a t : ℝ)
    (he : extendIntegralEquiv ℝ e '' F = heightGraph b a '' Q) :
    extendIntegralEquiv ℝ e '' ((fun x ↦ t • x) '' F) =
      heightGraph (t*b) (t*a) '' Q := by
  rw [image_image]
  have H (x : J → ℝ) : extendIntegralEquiv ℝ e (t • x) =
      t • extendIntegralEquiv ℝ e x := map_smul _ _ _
  simp only [H,← image_image,he]
  rw [image_image]
  congr 1
  funext x o
  cases o <;> simp [Pi.smul_apply,smul_eq_mul,mul_assoc]

/-- The chart separates the vertical lattice constraint from the
horizontal affine-span witness, at any real dilation t. -/
theorem chart_affine_lattice_iff [Fintype J] [Fintype K] (e : (J → ℤ) ≃ₗ[ℤ] Option K → ℤ)
    (F : Set (J → ℝ)) (Q : Set (K → ℝ)) (b a t : ℝ)
    (he : extendIntegralEquiv ℝ e '' F = heightGraph b a '' Q) :
    (∃ z : J → ℤ, castPoint z ∈ affineSpan ℝ ((fun x ↦ t • x) '' F)) ↔
      (∃ v : ℤ, (v:ℝ) = t*b) ∧
        ∃ w : K → ℤ, castPoint w ∈ affineSpan ℝ ((fun x ↦ (t*a) • x) '' Q) := by
  let L : (J → ℝ) →ᵃ[ℝ] (Option K → ℝ) :=
    (extendIntegralEquiv ℝ e).toLinearMap.toAffineMap
  let T : (K → ℝ) →ᵃ[ℝ] (K → ℝ) :=
    ((t*a) • LinearMap.id).toAffineMap
  have hL (z : J → ℤ) : L (castPoint z) = castPoint (e z) :=
    extendIntegralEquiv_int ℝ e z
  have hAs (z : J → ℤ) :
      castPoint z ∈ affineSpan ℝ ((fun x ↦ t • x) '' F) ↔
        castPoint (e z) ∈ affineSpan ℝ (heightGraph (t*b) (t*a) '' Q) := by
    have hh := scale_chart_image e F Q b a t he
    change L '' ((fun x ↦ t • x) '' F) = _ at hh
    rw [← hh,← AffineSubspace.map_span,← hL]
    constructor
    · intro hz
      exact ⟨_,hz,rfl⟩
    · rintro ⟨x,hx,hxz⟩
      exact ((extendIntegralEquiv ℝ e).injective hxz) ▸ hx
  have hCoord (z : Option K → ℤ) :
      castPoint z ∈ affineSpan ℝ (heightGraph (t*b) (t*a) '' Q) ↔
        (z none:ℝ) = t*b ∧ castPoint (fun j ↦ z (some j)) ∈
          affineSpan ℝ ((fun x ↦ (t*a) • x) '' Q) := by
    rw [← AffineSubspace.map_span]
    change _ ↔ _ ∧ castPoint (fun j ↦ z (some j)) ∈ affineSpan ℝ (T '' Q)
    rw [← AffineSubspace.map_span]
    constructor
    · rintro ⟨q,hq,hqz⟩
      exact ⟨(congrFun hqz none).symm,⟨q,hq,funext fun j ↦ congrFun hqz (some j)⟩⟩
    · rintro ⟨hv,⟨q,hq,hqz⟩⟩
      refine ⟨q,hq,funext fun o ↦ ?_⟩
      cases o with
      | none => exact hv.symm
      | some j => exact congrFun hqz j
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨h1,h2⟩ := (hCoord _).mp ((hAs z).mp hz)
    exact ⟨⟨_,h1⟩,⟨_,h2⟩⟩
  · rintro ⟨⟨v,hv⟩,⟨w,hw⟩⟩
    let z : Option K → ℤ := fun o ↦ o.elim v w
    refine ⟨e.symm z,(hAs _).mpr ?_⟩
    rw [LinearEquiv.apply_symm_apply]
    exact (hCoord z).mpr ⟨hv,hw⟩

/-- An affine embedding with a linear left inverse preserves exposed faces. -/
theorem exposed_affine_image_of_left_inverse {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : U →ᵃ[ℝ] V) (B : V →ₗ[ℝ] U) (hBA : Function.LeftInverse B A)
    {Q G : Set U} (hG : IsExposed ℝ Q G) :
    IsExposed ℝ (A '' Q) (A '' G) := by
  intro hn
  have hnG : G.Nonempty := by
    obtain ⟨_,x,hx,_⟩ := hn
    exact ⟨x,hx⟩
  obtain ⟨l,h⟩ := hG hnG
  let l' : StrongDual ℝ V := l.comp B.toContinuousLinearMap
  have hv (x : U) : l' (A x) = l x := by
    change l (B (A x)) = l x
    rw [hBA x]
  refine ⟨l',?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [h] at hx
    refine ⟨⟨x,hx.1,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [hv,hv]
    exact hx.2 z hz
  · rintro ⟨⟨x,hx,rfl⟩,hm⟩
    refine ⟨x,?_ ,rfl⟩
    rw [h]
    refine ⟨hx,fun y hy ↦ ?_⟩
    simpa only [hv] using hm (A y) ⟨y,hy,rfl⟩

private theorem affine_image_finrank_injective {U V : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (A : U →ᵃ[ℝ] V) (hinj : Function.Injective A.linear) (G : Set U) :
    Module.finrank ℝ (affineSpan ℝ (A '' G)).direction =
      Module.finrank ℝ (affineSpan ℝ G).direction := by
  rw [← AffineSubspace.map_span,AffineSubspace.map_direction]
  exact (Submodule.equivMapOfInjective A.linear hinj (affineSpan ℝ G).direction).finrank_eq.symm

theorem chart_finrank_eq [Fintype J] [Fintype K]
    (e : (J → ℤ) ≃ₗ[ℤ] Option K → ℤ) (F : Set (J → ℝ)) (Q : Set (K → ℝ))
    (b a : ℝ) (ha : a ≠ 0)
    (he : extendIntegralEquiv ℝ e '' F = heightGraph b a '' Q) :
    Module.finrank ℝ (affineSpan ℝ F).direction =
      Module.finrank ℝ (affineSpan ℝ Q).direction := by
  let E := extendIntegralEquiv ℝ e
  have he' : Module.finrank ℝ (affineSpan ℝ (E.toLinearMap.toAffineMap '' F)).direction =
      Module.finrank ℝ (affineSpan ℝ F).direction :=
    affine_image_finrank_injective _ E.injective F
  have hi : Function.Injective (heightGraph b a : (K → ℝ) →ᵃ[ℝ] (Option K → ℝ)).linear := by
    intro x y heq
    funext j
    have H := congrFun heq (some j)
    change a*x j = a*y j at H
    exact mul_left_cancel₀ ha H
  rw [← he']
  change Module.finrank ℝ (affineSpan ℝ (extendIntegralEquiv ℝ e '' F)).direction = _
  rw [he,affine_image_finrank_injective _ hi]

/-- Admissible dilation multipliers transfer to a normalized base. The
target multiplier is the old multiplier times the pane's horizontal scale. -/
theorem chart_faces_admissible [Fintype J] [Fintype K]
    (e : (J → ℤ) ≃ₗ[ℤ] Option K → ℤ) (F : Set (J → ℝ)) (Q : Set (K → ℝ))
    (b a : ℝ) (ha : a ≠ 0) (i k n : ℕ) (hn : (k:ℝ)*a = n)
    (he : extendIntegralEquiv ℝ e '' F = heightGraph b a '' Q)
    (hF : AllFacesMeetLattice F i k) :
    AllFacesMeetLattice Q i n := by
  let E := extendIntegralEquiv ℝ e
  let A : (K → ℝ) →ᵃ[ℝ] (J → ℝ) := E.symm.toLinearMap.toAffineMap.comp (heightGraph b a)
  let B : (J → ℝ) →ₗ[ℝ] (K → ℝ) :=
    (LinearMap.pi (fun j : K ↦ a⁻¹ • LinearMap.proj (some j))).comp E.toLinearMap
  have hc : Function.LeftInverse B A := by
    intro x
    funext j
    have H := congrFun (E.apply_symm_apply (heightGraph b a x)) (some j)
    change a⁻¹*(E (E.symm (heightGraph b a x)) (some j)) = _
    rw [H,heightGraph_some,← mul_assoc,inv_mul_cancel₀ ha,one_mul]
  have hlin : Function.Injective A.linear := by
    intro x y heq
    have HH : (heightGraph b a).linear x = (heightGraph b a).linear y := E.symm.injective heq
    funext j
    have H := congrFun HH (some j)
    change a*x j = a*y j at H
    exact mul_left_cancel₀ ha H
  have hAQ : A '' Q = F := by
    apply Set.image_injective.mpr E.injective
    change E '' (A '' Q) = E '' F
    rw [he,image_image]
    congr 1
    funext x
    exact E.apply_symm_apply _
  intro G hG hGn hd
  have hr := affine_image_finrank_injective A hlin G
  have hg := exposed_affine_image_of_left_inverse A B hc hG
  rw [hAQ] at hg
  obtain ⟨z,hz⟩ := hF (A '' G) hg (hGn.image A) (hr.trans hd)
  have heG : E '' (A '' G) = heightGraph b a '' G := by
    rw [image_image]
    congr 1
    funext x
    exact E.apply_symm_apply _
  obtain ⟨_,w,hw⟩ := (chart_affine_lattice_iff e (A '' G) G b a k heG).mp ⟨z,hz⟩
  exact ⟨w,hn ▸ hw⟩

#print axioms chart_faces_admissible
#print axioms chart_affine_lattice_iff
end
end KiwiLean.R001
