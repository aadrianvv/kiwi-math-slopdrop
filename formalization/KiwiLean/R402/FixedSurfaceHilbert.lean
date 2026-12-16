import KiwiLean.R402.FixedSurfaceContradiction
import KiwiLean.R402.NormalizedHilbert
import KiwiLean.R402.HyperplaneSequence

/-!
# R402 §5: the actual degreewise Hilbert function of S/(P)

The homogeneous component of a product by P is computed by shifting
the degree by deg P. The grade of (P) is precisely the range of this
multiplication, and multiplication is injective for P ≠ 0.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedSurfaceHilbert

open Module MvPolynomial
open scoped BigOperators
open R401.ApolarTrace R401.InverseSystemQuotient
open HyperplaneSequence FixedSurfaceContradiction

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ : Type*} [Field K]

/-- The homogeneous part of P g is P times the shifted homogeneous part of g. -/
theorem component_mul_homogeneous {b r : ℕ} (P : H σ K b) (g : MvPolynomial σ K) (enough : b ≤ r) :
    homogeneousComponent r ((P : MvPolynomial σ K) * g) =
      (P : MvPolynomial σ K) * homogeneousComponent (r - b) g := by
  have h := DirectSum.coe_decompose_mul_of_left_mem_of_le (H σ K) (b := g) P.property enough
  simpa only [decompose_eq_component] using h

theorem component_mul_homogeneous_zero {b r : ℕ} (P : H σ K b) (g : MvPolynomial σ K)
    (lower : r < b) : homogeneousComponent r ((P : MvPolynomial σ K) * g) = 0 := by
  have h := DirectSum.coe_decompose_mul_of_left_mem_of_not_le (H σ K) (b := g) P.property
    lower.not_ge
  simpa only [decompose_eq_component] using h

/-- Multiplication by P into degree r, including the true equality r=b+(r-b). -/
def degreeProduct {b r : ℕ} (P : H σ K b) (enough : b ≤ r) :
    H σ K (r - b) →ₗ[K] H σ K r :=
  ((LinearMap.mulLeft K (P : MvPolynomial σ K)).domRestrict (H σ K (r - b))).codRestrict _
    (fun q => by
      have h := MvPolynomial.homogeneousSubmodule_mul b (r - b)
        (Submodule.mul_mem_mul P.property q.property)
      rwa [Nat.add_sub_of_le enough] at h)

theorem degreeProduct_injective {b r : ℕ} (P : H σ K b) (enough : b ≤ r)
    (nonzero : (P : MvPolynomial σ K) ≠ 0) : Function.Injective (degreeProduct P enough) := by
  intro f g equal
  apply Subtype.ext
  exact mul_left_cancel₀ nonzero (congrArg Subtype.val equal)

/-- The actual grade r part of the principal ideal is the image of multiplication by P. -/
theorem principalDegree_eq_range {b r : ℕ} (P : H σ K b) (enough : b ≤ r) :
    idealDegree (Ideal.span {(P : MvPolynomial σ K)}) r = (degreeProduct P enough).range := by
  ext f
  change (f : MvPolynomial σ K) ∈ Ideal.span {(P : MvPolynomial σ K)} ↔
    ∃ g : H σ K (r - b), degreeProduct P enough g = f
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨⟨homogeneousComponent (r - b) g, homogeneousComponent_mem _ _⟩, Subtype.ext ?_⟩
    change (P : MvPolynomial σ K) * homogeneousComponent (r - b) g = (f : MvPolynomial σ K)
    calc
      _ = homogeneousComponent r ((P : MvPolynomial σ K) * g) :=
        (component_mul_homogeneous P g enough).symm
      _ = _ := hg ▸ homogeneousComponent_eq_self f.property
  · rintro ⟨g, hg⟩
    exact ⟨g, (congrArg Subtype.val hg).symm⟩

/-- There is no degree-r element of (P) below degree b. -/
theorem principalDegree_eq_bot {b r : ℕ} (P : H σ K b) (lower : r < b) :
    idealDegree (Ideal.span {(P : MvPolynomial σ K)}) r = ⊥ := by
  apply bot_unique
  intro f hf
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hf
  change (f : MvPolynomial σ K) = (P : MvPolynomial σ K) * g at hg
  apply (Submodule.mem_bot _).mpr
  apply Subtype.ext
  calc
    (f : MvPolynomial σ K) = homogeneousComponent r (f : MvPolynomial σ K) :=
      (homogeneousComponent_eq_self f.property).symm
    _ = 0 := by rw [hg, component_mul_homogeneous_zero P g lower]

/-- Dimension of a quotient piece in arbitrary finite coordinate type, expressed
using actual degree-space dimensions. -/
theorem principalHilbert_subtract [Finite σ] {b : ℕ} (P : H σ K b)
    (nonzero : (P : MvPolynomial σ K) ≠ 0) (r : ℕ) :
    finrank K (quotientPiece (Ideal.span {(P : MvPolynomial σ K)}) r) =
      finrank K (H σ K r) - (if b ≤ r then finrank K (H σ K (r - b)) else 0) := by
  let _ : Module.Finite K (H σ K r) := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg σ K r)
  have rank := (idealDegree (Ideal.span {(P : MvPolynomial σ K)}) r).finrank_quotient_add_finrank
  change finrank K (quotientPiece (Ideal.span {(P : MvPolynomial σ K)}) r) +
    finrank K (idealDegree (Ideal.span {(P : MvPolynomial σ K)}) r) = finrank K (H σ K r) at rank
  by_cases enough : b ≤ r
  · rw [principalDegree_eq_range P enough,
      LinearMap.finrank_range_of_inj (degreeProduct_injective P enough nonzero)] at rank
    rw [ite_eq_left enough]
    omega
  · rw [principalDegree_eq_bot P (lt_of_not_ge enough), finrank_bot, add_zero] at rank
    rw [ite_eq_right enough, Nat.sub_zero]
    exact rank

/-- Transport a homogeneous grade by a literal relabeling of the coordinates. -/
def renameGrade {τ : Type*} (e : σ ≃ τ) (r : ℕ) : H σ K r ≃ₗ[K] H τ K r where
  toFun f := ⟨rename e f, f.property.rename_isHomogeneous⟩
  invFun f := ⟨rename e.symm f, f.property.rename_isHomogeneous⟩
  left_inv f := Subtype.ext ((MvPolynomial.renameEquiv K e).symm_apply_apply f.val)
  right_inv f := Subtype.ext ((MvPolynomial.renameEquiv K e).apply_symm_apply f.val)
  map_add' f g := Subtype.ext (map_add (rename e) f.val g.val)
  map_smul' c f := Subtype.ext (map_smul (rename e).toLinearMap c f.val)

/-- N(r) is the Hilbert function of the genuine quotient S/(P), with the coordinates
identified with four variables. The zero-below-degree case is included. -/
theorem principalHilbert_four (e : σ ≃ Fin 4) {b : ℕ} (P : H σ K b)
    (nonzero : (P : MvPolynomial σ K) ≠ 0) (r : ℕ) :
    finrank K (quotientPiece (Ideal.span {(P : MvPolynomial σ K)}) r) = hypersurfaceHF b r := by
  let _ : Finite σ := Finite.of_injective e e.injective
  have size (i : ℕ) : finrank K (H σ K i) = (i + 3).choose 3 :=
    (renameGrade (K := K) e i).finrank_eq.trans (NormalizedHilbert.homogeneous_finrank 3 K i)
  rw [principalHilbert_subtract P nonzero, size, size, hypersurfaceHF]
  by_cases enough : b ≤ r
  · rw [ite_eq_left enough, show r - b + 3 = r + 3 - b by omega]
  · rw [ite_eq_right enough, Nat.choose_eq_zero_of_lt (show r + 3 - b < 3 by omega)]

end

end KiwiLean.R402.FixedSurfaceHilbert
