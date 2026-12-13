import Mathlib.Algebra.Order.Floor.Ring
import KiwiLean.R001.LatticeSlices
import KiwiLean.Wave3_7Degree

/-! Primitive support forms and rational normalized pyramid bases. Coordinate
changes preserve the exact lattice points and leave a rational slice
polytope, so the closed and half-open finite sums can be used inductively. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set Finset
noncomputable section

variable {J K : Type*} [Fintype J] [Fintype K]

def projectScaled (R : Type*) [CommRing R] (a : R) :
    (Option K → R) →ₗ[R] K → R :=
  LinearMap.pi (fun i ↦ a • LinearMap.proj (some i))


theorem projectAfter_rational
    (e : (J → ℤ) ≃ₗ[ℤ] Option K → ℤ) (a : ℚ)
    {F : Set (J → ℝ)} (hF : IsRationalPolytope F) :
    IsRationalPolytope (projectScaled ℝ (a:ℝ) '' (extendIntegralEquiv ℝ e '' F)) := by
  classical
  obtain ⟨V,rfl⟩ := hF
  let f := (projectScaled ℚ a).comp (extendIntegralEquiv ℚ e).toLinearMap
  let g := (projectScaled ℝ (a:ℝ)).comp (extendIntegralEquiv ℝ e).toLinearMap
  have he (z : J → ℚ) : g (rationalPoint z) = rationalPoint (f z) := by
    funext j
    change (a:ℝ)*extendIntegralEquiv ℝ e (rationalPoint z) (some j) =
      ((a*extendIntegralEquiv ℚ e z (some j):ℚ):ℝ)
    have h := congrFun (extendIntegralEquiv_map ℚ (Rat.castHom ℝ) e z) (some j)
    change extendIntegralEquiv ℝ e (rationalPoint z) (some j) =
      (extendIntegralEquiv ℚ e z (some j):ℝ) at h
    rw [h,Rat.cast_mul]
  refine ⟨V.image f,?_⟩
  rw [Set.image_image]
  change g '' convexHull ℝ _ = _
  rw [LinearMap.image_convexHull,Finset.coe_image,Set.image_image,Set.image_image]
  simp only [he]

private theorem linear_image_radial {U V : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (L : U →ₗ[ℝ] V) (Q : Set U) (T : Set ℝ) :
    L '' radialPiece Q T = radialPiece (L '' Q) T := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases hy with he | ⟨t,ht,htp,z,hz,rfl⟩
    · left
      rw [show y=0 from he,map_zero]
      rfl
    · exact Or.inr ⟨t,ht,htp,L z,⟨z,hz,rfl⟩,(map_smul L t z).symm⟩
  · rintro (he | ⟨t,ht,htp,z,⟨y,hy,rfl⟩,rfl⟩)
    · rw [show x=0 from he]
      exact ⟨0,Or.inl rfl,map_zero L⟩
    · exact ⟨t • y,Or.inr ⟨t,ht,htp,y,hy,rfl⟩,map_smul L t y⟩

/-- A rational base in a positive rational primitive-height plane is
transformed to the height-h graph of one rational normalized base. -/
theorem primitive_normalized_base (f : (J → ℤ) →ₗ[ℤ] ℤ) (hf : Function.Surjective f)
    (F : Set (J → ℝ)) (hF : IsRationalPolytope F) (h : ℚ) (hh : 0 < h)
    (hplane : ∀ x ∈ F, realHeight f x = (h:ℝ)) :
    ∃ (d : ℕ) (e : (J → ℤ) ≃ₗ[ℤ] Option (Fin d) → ℤ) (Q : Set (Fin d → ℝ)),
      Fintype.card J = d+1 ∧ IsRationalPolytope Q ∧
      extendIntegralEquiv ℝ e '' F = embedBase (h:ℝ) '' Q := by
  obtain ⟨d,e,_,he⟩ := primitive_real_coordinates f hf
  let L := extendIntegralEquiv ℝ e
  let P := projectScaled ℝ ((h:ℝ)⁻¹) (K := Fin d)
  let Q := P '' (L '' F)
  have hc : Fintype.card J = d+1 := by
    simpa [Module.finrank_pi,Nat.add_comm] using L.finrank_eq
  have hQ : IsRationalPolytope Q := by
    simpa only [Rat.cast_inv] using projectAfter_rational e h⁻¹ hF
  refine ⟨d,e,Q,hc,hQ,?_⟩
  have hR : (h:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨P (L x),⟨L x,⟨x,hx,rfl⟩,rfl⟩,?_⟩
    funext i
    cases i with
    | none => exact ((he x).trans (hplane x hx)).symm
    | some j =>
      change (h:ℝ)*((h:ℝ)⁻¹ * L x (some j)) = _
      rw [← mul_assoc,mul_inv_cancel₀ hR,one_mul]
  · rintro ⟨y,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    refine ⟨x,hx,?_⟩
    funext i
    cases i with
    | none => exact (he x).trans (hplane x hx)
    | some j =>
      change L x (some j) = (h:ℝ)*((h:ℝ)⁻¹ * L x (some j))
      rw [← mul_assoc,mul_inv_cancel₀ hR,one_mul]

/-- Evaluate both pyramid counts using a specified normalized chart. -/
theorem pyramid_counts_of_chart (e : (J → ℤ) ≃ₗ[ℤ] Option K → ℤ)
    (F : Set (J → ℝ)) (Q : Set (K → ℝ)) (h : ℚ) (hh : 0 < h)
    (hQ : IsRationalPolytope Q)
    (he : extendIntegralEquiv ℝ e '' F = embedBase (h:ℝ) '' Q)
    (k : ℕ) (hk : 0 < k) :
    (dilatedLattice k (radialPiece F (Icc 0 1))).ncard =
      1 + ∑ n ∈ Finset.Icc 1 (⌊(k:ℝ)*(h:ℝ)⌋.toNat), (dilatedLattice n Q).ncard ∧
    (dilatedLattice k (radialPiece F (Ico 0 1))).ncard =
      1 + ∑ n ∈ Finset.Ico 1 (⌈(k:ℝ)*(h:ℝ)⌉.toNat), (dilatedLattice n Q).ncard := by
  have hop : (0:ℝ) < h := by exact_mod_cast hh
  have hfinite (n : ℕ) (hn : 0 < n) := rational_dilatedLattice_finite Q hQ n hn
  have heq (T : Set ℝ) :
      (dilatedLattice k (radialPiece F T)).ncard =
        (dilatedLattice k (radialPiece (embedBase (h:ℝ) '' Q) T)).ncard := by
    have eq := Nat.card_congr (normalizedLatticeEquiv e k (radialPiece F T))
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at eq
    rw [eq]
    change (dilatedLattice k ((extendIntegralEquiv ℝ e).toLinearMap '' radialPiece F T)).ncard = _
    rw [linear_image_radial]
    change (dilatedLattice k (radialPiece (extendIntegralEquiv ℝ e '' F) T)).ncard = _
    rw [he]
  exact ⟨(heq _).trans (closed_pyramid_count Q h hop k hk hfinite),
    (heq _).trans (open_base_pyramid_count Q h hop k hk hfinite)⟩

/-- For an actual primitive rational support form, both pyramid counts
reduce exactly to the same lower-dimensional rational polytope. -/
theorem primitive_pyramid_counts (f : (J → ℤ) →ₗ[ℤ] ℤ) (hf : Function.Surjective f)
    (F : Set (J → ℝ)) (hF : IsRationalPolytope F) (h : ℚ) (hh : 0 < h)
    (hplane : ∀ x ∈ F, realHeight f x = (h:ℝ)) :
    ∃ (d : ℕ) (Q : Set (Fin d → ℝ)), Fintype.card J = d+1 ∧ IsRationalPolytope Q ∧
      ∀ k : ℕ, 0 < k →
        (dilatedLattice k (radialPiece F (Icc 0 1))).ncard =
          1 + ∑ n ∈ Finset.Icc 1 (⌊(k:ℝ)*(h:ℝ)⌋.toNat), (dilatedLattice n Q).ncard ∧
        (dilatedLattice k (radialPiece F (Ico 0 1))).ncard =
          1 + ∑ n ∈ Finset.Ico 1 (⌈(k:ℝ)*(h:ℝ)⌉.toNat), (dilatedLattice n Q).ncard := by
  obtain ⟨d,e,Q,hc,hQ,he⟩ := primitive_normalized_base f hf F hF h hh hplane
  refine ⟨d,Q,hc,hQ,?_⟩
  intro k hk
  exact pyramid_counts_of_chart e F Q h hh hQ he k hk

#print axioms primitive_normalized_base
#print axioms primitive_pyramid_counts
end
end KiwiLean.R001
