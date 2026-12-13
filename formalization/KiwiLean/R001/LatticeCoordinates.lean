import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Basic.Real.Basic

/-! A primitive integral height can be made the distinguished coordinate
by a lattice isomorphism compatible over ℤ, ℚ and ℝ. -/
namespace KiwiLean.R001
noncomputable section

section ScalarExtension
variable {J K L : Type*} [Fintype J] [Fintype K]
variable (R : Type*) [CommRing R]

/-- Cast the matrix in the standard coordinate bases. -/
def extendIntegral (f : (J → ℤ) →ₗ[ℤ] K → ℤ) : (J → R) →ₗ[R] K → R := by
  classical
  exact Matrix.toLin' (f.toMatrix'.map (Int.castRingHom R))

omit [Fintype K] in
@[simp] theorem extendIntegral_int (f : (J → ℤ) →ₗ[ℤ] K → ℤ) (z : J → ℤ) :
    extendIntegral R f (fun j ↦ (z j:R)) = fun k ↦ (f z k:R) := by
  classical
  unfold extendIntegral
  rw [Matrix.toLin'_apply]
  funext k
  have h := (Int.castRingHom R).map_mulVec f.toMatrix' z k
  rw [LinearMap.toMatrix'_mulVec] at h
  exact h.symm

@[simp] theorem extendIntegral_id :
    extendIntegral R (LinearMap.id : (J → ℤ) →ₗ[ℤ] J → ℤ) = LinearMap.id := by
  classical
  unfold extendIntegral
  rw [LinearMap.toMatrix'_id]
  change Matrix.toLin' ((1 : Matrix J J ℤ).map (Int.castRingHom R)) = _
  rw [Matrix.map_one,Matrix.toLin'_one] <;> simp

theorem extendIntegral_comp (f : (K → ℤ) →ₗ[ℤ] L → ℤ) (g : (J → ℤ) →ₗ[ℤ] K → ℤ) :
    extendIntegral R (f.comp g) = (extendIntegral R f).comp (extendIntegral R g) := by
  classical
  unfold extendIntegral
  rw [LinearMap.toMatrix'_comp,Matrix.map_mul,Matrix.toLin'_mul]

/-- An integral coordinate change remains an equivalence after scalar extension. -/
def extendIntegralEquiv (e : (J → ℤ) ≃ₗ[ℤ] K → ℤ) :
    (J → R) ≃ₗ[R] K → R :=
  LinearEquiv.ofLinearMap (extendIntegral R e.toLinearMap) (extendIntegral R e.symm.toLinearMap)
    (by rw [← extendIntegral_comp,LinearEquiv.comp_symm,extendIntegral_id])
    (by rw [← extendIntegral_comp,LinearEquiv.symm_comp,extendIntegral_id])

theorem extendIntegralEquiv_int (e : (J → ℤ) ≃ₗ[ℤ] K → ℤ) (z : J → ℤ) :
    extendIntegralEquiv R e (fun j ↦ (z j:R)) = fun k ↦ (e z k:R) :=
  extendIntegral_int R e.toLinearMap z

/-- Casting entries of a coordinate vector commutes with the integral
matrix over any intermediate coefficient ring. -/
theorem extendIntegralEquiv_map {S : Type*} [CommRing S] (φ : R →+* S)
    (e : (J → ℤ) ≃ₗ[ℤ] K → ℤ) (x : J → R) :
    extendIntegralEquiv S e (fun j ↦ φ (x j)) = fun k ↦ φ (extendIntegralEquiv R e x k) := by
  classical
  funext k
  change extendIntegral S e.toLinearMap (fun j ↦ φ (x j)) k =
    φ (extendIntegral R e.toLinearMap x k)
  simp only [extendIntegral,Matrix.toLin'_apply]
  have h := φ.map_mulVec (e.toLinearMap.toMatrix'.map (Int.castRingHom R)) x k
  rw [Matrix.map_map] at h
  have he : φ ∘ (Int.castRingHom R) = Int.castRingHom S := by
    funext z
    exact map_intCast φ z
  rw [he] at h
  exact h.symm

end ScalarExtension

section Split
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Split off a primitive height using one integral vector at height one. -/
def splitHeight (f : M →ₗ[R] R) (v : M) (hv : f v = 1) :
    M ≃ₗ[R] f.ker × R where
  toFun x := (⟨x - f x • v,by simp [LinearMap.mem_ker,hv]⟩,f x)
  invFun x := x.1.1 + x.2 • v
  left_inv x := by simp
  right_inv x := by
    have hc : f (x.1.1 + x.2 • v) = x.2 := by simp [show f x.1.1 = 0 from x.1.2,hv]
    apply Prod.ext
    · apply Subtype.ext
      change x.1.1 + x.2 • v - f (x.1.1 + x.2 • v) • v = x.1.1
      rw [hc,add_sub_cancel_right]
    · exact hc
  map_add' x y := by
    refine Prod.ext (Subtype.ext ?_) (map_add f x y)
    change x+y-f (x+y) • v = (x-f x • v)+(y-f y • v)
    rw [map_add,add_smul]
    abel
  map_smul' c x := by
    refine Prod.ext (Subtype.ext ?_) (map_smul f c x)
    change c • x - f (c • x) • v = c • (x-f x • v)
    rw [map_smul,smul_sub,smul_smul]
    rfl

@[simp] theorem splitHeight_snd (f : M →ₗ[R] R) (v : M) (hv : f v = 1) (x : M) :
    (splitHeight f v hv x).2 = f x := rfl
end Split

section Primitive
variable {J : Type*} [Fintype J]

/-- Integral coordinates in which the primitive height is the none
coordinate. The horizontal axes are indexed by a finite kernel basis. -/
theorem primitive_integral_coordinates (f : (J → ℤ) →ₗ[ℤ] ℤ) (h : Function.Surjective f) :
    ∃ (d : ℕ) (e : (J → ℤ) ≃ₗ[ℤ] Option (Fin d) → ℤ),
      ∀ z, e z none = f z := by
  obtain ⟨v,hv⟩ := h 1
  obtain ⟨d,B⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := f.ker)
  let e := (splitHeight f v hv).trans ((B.equivFun.prodCongr (LinearEquiv.refl ℤ ℤ)).trans
    ((LinearEquiv.prodComm ℤ (Fin d → ℤ) ℤ).trans
      (LinearEquiv.piOptionEquivProd (M := fun _ : Option (Fin d) ↦ ℤ) ℤ).symm))
  exact ⟨d,e,fun _ ↦ rfl⟩

/-- The distinguished coordinate is still exactly the height after
extending the primitive change of coordinates to a commutative ring. -/
theorem extendIntegralEquiv_height (R : Type*) [CommRing R] {K : Type*} [Fintype K]
    (e : (J → ℤ) ≃ₗ[ℤ] K → ℤ) (a : K) (f : (J → ℤ) →ₗ[ℤ] ℤ)
    (hf : ∀ z, e z a = f z) (x : J → R) :
    letI := Classical.decEq J
    extendIntegralEquiv R e x a = ∑ j : J, ((f (Pi.single j 1):ℤ):R)*x j := by
  classical
  change extendIntegral R e.toLinearMap x a = _
  unfold extendIntegral
  rw [Matrix.toLin'_apply,Matrix.mulVec]
  simp [dotProduct,LinearMap.toMatrix'_apply,hf]

/-- The extension of an integral row to real coordinates. -/
def realHeight (f : (J → ℤ) →ₗ[ℤ] ℤ) : (J → ℝ) →ₗ[ℝ] ℝ := by
  classical
  exact ∑ j : J, ((f (Pi.single j 1):ℤ):ℝ) • LinearMap.proj j

theorem primitive_real_coordinates (f : (J → ℤ) →ₗ[ℤ] ℤ) (h : Function.Surjective f) :
    ∃ (d : ℕ) (e : (J → ℤ) ≃ₗ[ℤ] Option (Fin d) → ℤ),
      (∀ z, e z none = f z) ∧ (∀ x, extendIntegralEquiv ℝ e x none = realHeight f x) := by
  obtain ⟨d,e,he⟩ := primitive_integral_coordinates f h
  refine ⟨d,e,he,?_⟩
  intro x
  rw [extendIntegralEquiv_height ℝ e none f he x]
  simp [realHeight,LinearMap.sum_apply]

end Primitive

#print axioms primitive_real_coordinates
#print axioms extendIntegralEquiv_map
#print axioms extendIntegralEquiv_int
#print axioms extendIntegralEquiv_height
end
end KiwiLean.R001
