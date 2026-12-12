import RationalSliceStability
import Mathlib.Algebra.MvPolynomial.Equiv
namespace KiwiLean.P3a
open MvPolynomial

noncomputable def axisShearHom {σ : Type*} (u : σ→ℚ) :
    MvPolynomial (Option σ) ℚ →ₐ[ℚ] MvPolynomial (Option σ) ℚ :=
  MvPolynomial.aeval (fun o => o.elim (X none) (fun i => X (some i)+C (u i)*X none))

@[simp] theorem axisShearHom_none {σ : Type*} (u : σ→ℚ) :
    axisShearHom u (X none) = X none := aeval_X _ _

@[simp] theorem axisShearHom_some {σ : Type*} (u : σ→ℚ) (i : σ) :
    axisShearHom u (X (some i)) = X (some i)+C (u i)*X none := aeval_X _ _

theorem axisShearHom_comp_neg {σ : Type*} (u : σ→ℚ) :
    (axisShearHom u).comp (axisShearHom (-u)) = AlgHom.id ℚ _ := by
  apply algHom_ext
  intro o
  cases o with
  | none => simp
  | some i =>
    simp only [AlgHom.comp_apply,AlgHom.id_apply,axisShearHom_some,map_add,map_mul,
      algHom_C,algebraMap_eq,axisShearHom_none,Pi.neg_apply,map_neg]
    ring

noncomputable def axisShear {σ : Type*} (u : σ→ℚ) :
    MvPolynomial (Option σ) ℚ ≃ₐ[ℚ] MvPolynomial (Option σ) ℚ :=
  AlgEquiv.ofAlgHom (axisShearHom u) (axisShearHom (-u))
    (axisShearHom_comp_neg u) (by simpa only [neg_neg] using axisShearHom_comp_neg (-u))

/-- The algebraic shear is the same invertible linear change in the
complex points where the analytic quotient is evaluated. -/
theorem eval_axisShear {σ : Type*} (u : σ→ℚ) (P : MvPolynomial (Option σ) ℚ)
    (t : σ→ℂ) (z : ℂ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun o => o.elim z t) (axisShear u P) =
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun o => o.elim z (fun i => t i+(u i:ℂ)*z)) P := by
  let f : MvPolynomial (Option σ) ℚ →ₐ[ℚ] ℂ := aeval (fun o => o.elim z t)
  let g : MvPolynomial (Option σ) ℚ →ₐ[ℚ] ℂ :=
    aeval (fun o => o.elim z (fun i => t i+(u i:ℂ)*z))
  have he : f.comp (axisShearHom u) = g := by
    apply algHom_ext
    intro o
    cases o with
    | none => simp [f,g]
    | some i =>
      simp only [AlgHom.comp_apply,axisShearHom_some,map_add,map_mul, f,g,aeval_X,aeval_C,
        Option.elim_some,Option.elim_none]
      rfl
  exact congrArg (fun h : MvPolynomial (Option σ) ℚ →ₐ[ℚ] ℂ => h P) he

#print axioms eval_axisShear
end KiwiLean.P3a
