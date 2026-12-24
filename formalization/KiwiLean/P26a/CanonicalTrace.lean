module

public import KiwiLean.P26a.CanonicalQuotient

public section

/-!
# Top degree and the trace on the canonical quotient

The defining ideal is homogeneous. Consequently projecting onto the
degree-five component descends to the quotient. A one-dimensional
degree-five piece therefore supplies the required trace, extended by
zero on lower components.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Canonical

open MvPolynomial Module

attribute [local instance] MvPolynomial.gradedAlgebra

variable {V F : Type*} [Field F] [Fintype V] {d : ℕ} (Δ : Complex V) (θ : Fin d → V → F)

theorem graded : (Δ.reduced θ).IsHomogeneous (homogeneousSubmodule V F) := by
  apply Ideal.IsHomogeneous.sup
  · apply Ideal.homogeneous_span
    rintro _ ⟨s, _, rfl⟩
    exact ⟨_, IsHomogeneous.prod s X (fun _ => 1) (fun v _ => isHomogeneous_X F v)⟩
  · apply Ideal.homogeneous_span
    rintro _ ⟨i, rfl⟩
    exact ⟨1, form_hom (θ i)⟩

/-- Descend projection onto degree k. -/
theorem projection (k : ℕ) :
    ∃ π : Ring Δ θ →ₗ[F] Ring Δ θ, ∀ j, ∀ x ∈ linear Δ θ ^ j,
      π x = if k = j then x else 0 := by
  let f := (project Δ θ).toLinearMap.comp (homogeneousComponent k)
  let U := (Δ.reduced θ).restrictScalars F
  have ker : U ≤ f.ker := by
    intro p hp
    apply LinearMap.mem_ker.mpr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneousComponent_mem_of_mem (graded Δ θ) hp k)
  let π := U.liftQ f ker
  refine ⟨π, fun j x hx => ?_⟩
  rw [← component] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  change f p = if k = j then project Δ θ p else 0
  rw [LinearMap.comp_apply, homogeneousComponent_of_mem hp]
  split
  · rfl
  · exact map_zero _

variable {Δ θ} [FiniteDimensional F (Ring Δ θ)]

theorem trace_exists (dim : finrank F (linear Δ θ ^ 5 : Submodule F (Ring Δ θ)) = 1) :
    ∃ tr : Ring Δ θ →ₗ[F] F,
      (∀ k ≤ 4, ∀ x ∈ linear Δ θ ^ k, tr x = 0) ∧
      ∀ x ∈ linear Δ θ ^ 5, tr x = 0 → x = 0 := by
  let U : Submodule F (Ring Δ θ) := linear Δ θ ^ 5
  let e := LinearEquiv.ofFinrankEq (R := F) U F (dim.trans (finrank_self F).symm)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend e.toLinearMap
  obtain ⟨π, hπ⟩ := projection Δ θ 5
  refine ⟨g.comp π, ?_, ?_⟩
  · intro k hk x hx
    rw [LinearMap.comp_apply, hπ k x hx, ite_eq_right (by omega), map_zero]
  · intro x hx zero
    rw [LinearMap.comp_apply, hπ 5 x hx, ite_eq_left rfl] at zero
    have eq : e ⟨x, hx⟩ = 0 := by
      change e.toLinearMap ⟨x, hx⟩ = 0
      rw [← hg]
      exact zero
    have hz : (⟨x, hx⟩ : U) = 0 := e.injective (by rw [eq, map_zero])
    exact congrArg Subtype.val hz

#print axioms graded
#print axioms trace_exists

end KiwiLean.P26a.FaceRing.Canonical
