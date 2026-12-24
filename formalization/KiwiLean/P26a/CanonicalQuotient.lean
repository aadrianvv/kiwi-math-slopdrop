module

public import KiwiLean.P26a.BaseFieldInput

public section

/-!
# The actual quotient of the polynomial face ring

Use the quotient by nonfaces and the five parameter forms directly.
Every homogeneous piece is a power of the degree-one subspace. The
surjection, the sum of the vertex variables, and generation by products
are consequences of this presentation.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Canonical

noncomputable section

open GradedPencil PencilBridge MvPolynomial Module

variable {V F T n : Type*} [Field F] [Fintype V] {d : ℕ} (Δ : Complex V) (θ : Fin d → V → F)

abbrev Ring := MvPolynomial V F ⧸ Δ.reduced θ

@[expose] def project : MvPolynomial V F →ₐ[F] Ring Δ θ := Ideal.Quotient.mkₐ F (Δ.reduced θ)

@[expose] def vertex (i : V) := project Δ θ (X i)

@[expose] def linear : Submodule F (Ring Δ θ) :=
  Submodule.span F (Set.range (vertex Δ θ))

theorem component (k : ℕ) :
    (homogeneousSubmodule V F k).map (project Δ θ).toLinearMap = linear Δ θ ^ k := by
  rw [← homogeneousSubmodule_one_pow F k, Submodule.map_pow,
    homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
  rfl

@[expose] def var (i : V) : linear Δ θ :=
  ⟨vertex Δ θ i, Submodule.subset_span (Set.mem_range_self i)⟩

@[expose] def pieces : Pieces F (Ring Δ θ) where
  T := linear Δ θ
  R := linear Δ θ ^ 2
  S := linear Δ θ ^ 3
  tt x y := by rw [pow_two]; exact Submodule.mul_mem_mul x.property y.property
  tr x y := by rw [pow_succ']; exact Submodule.mul_mem_mul x.property y.property
  ell := ∑ i, var Δ θ i

@[expose] def data : QuotientData Δ θ (pieces Δ θ) where
  a := var Δ θ
  span := by
    apply Submodule.map_injective_of_injective (linear Δ θ).injective_subtype
    erw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]
    rfl
  ker := by
    have eq : vertexEval (P := pieces Δ θ) (var Δ θ) = project Δ θ := by
      apply MvPolynomial.algHom_ext
      intro i
      erw [vertexEval, aeval_X]
      rfl
    rw [eq]
    exact Ideal.Quotient.mkₐ_ker F (Δ.reduced θ)

theorem span_basis (t : Basis T F (linear Δ θ)) :
    Submodule.span F (Set.range (fun i => (t i : Ring Δ θ))) = linear Δ θ := by
  have eq := congrArg (Submodule.map (linear Δ θ).subtype) t.span_eq
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at eq
  exact eq

theorem basis_component (t : Basis T F (linear Δ θ)) (k : ℕ) :
    homogeneous (P := pieces Δ θ) t k = linear Δ θ ^ k := by
  erw [homogeneous, ← homogeneousSubmodule_one_pow F k, Submodule.map_pow,
    homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
  simp only [Function.comp_def, AlgHom.toLinearMap_apply, aeval_X]
  exact congrArg (· ^ k) (span_basis Δ θ t)

theorem generated (t : Basis T F (linear Δ θ)) :
    Submodule.span F (Set.range (fun ij : T × T =>
      mul₁ (pieces Δ θ) (t ij.1) (t ij.2))) = ⊤ := by
  apply Submodule.map_injective_of_injective (pieces Δ θ).R.injective_subtype
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]
  let S := Set.range fun i => (t i : Ring Δ θ)
  have eq : Set.range ((pieces Δ θ).R.subtype ∘ (fun ij : T × T =>
      mul₁ (pieces Δ θ) (t ij.1) (t ij.2))) = Set.image2 (· * ·) S S := by
    ext x
    constructor
    · rintro ⟨⟨i,j⟩, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, (mul₁_coe (pieces Δ θ) (t i) (t j)).symm⟩
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨(i,j), mul₁_coe (pieces Δ θ) _ _⟩
  rw [eq]
  change Submodule.span F (Set.image2 (· * ·) S S) = linear Δ θ ^ 2
  rw [pow_two, ← span_basis Δ θ t, Submodule.span_mul_span]
  rfl

theorem middle_nontrivial (h : linear Δ θ ^ 5 ≠ ⊥) : Nontrivial (pieces Δ θ).R := by
  apply Submodule.nontrivial_iff_ne_bot.mpr
  intro eq
  change linear Δ θ ^ 2 = ⊥ at eq
  apply h
  rw [show 5 = 2+3 from rfl, pow_add, eq, Submodule.bot_mul]

#print axioms data
#print axioms generated
#print axioms basis_component

end
end KiwiLean.P26a.FaceRing.Canonical
