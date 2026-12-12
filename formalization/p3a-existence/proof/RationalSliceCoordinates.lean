import RationalShear
namespace KiwiLean.P3a
open MvPolynomial
open scoped Topology

theorem eval_rational_axis_slice {σ : Type*} (P : MvPolynomial (Option σ) ℚ)
    (t : σ→ℂ) (z : ℂ) :
    (specializeRationalSlice (optionEquivLeft ℚ σ P) t).eval z =
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun o => o.elim z t) P := by
  let f : MvPolynomial σ ℚ →ₐ[ℚ] ℂ := aeval t
  let h : Polynomial (MvPolynomial σ ℚ) →ₐ[ℚ] ℂ :=
    { toRingHom := Polynomial.eval₂RingHom f.toRingHom z
      commutes' := fun c => by
        change Polynomial.eval₂ f.toRingHom z (Polynomial.C (MvPolynomial.C c)) = _
        rw [Polynomial.eval₂_C]
        exact f.commutes c }
  let g : MvPolynomial (Option σ) ℚ →ₐ[ℚ] ℂ := aeval (fun o => o.elim z t)
  have he : h.comp (optionEquivLeft ℚ σ).toAlgHom = g := by
    apply algHom_ext
    intro o
    cases o with
    | none =>
      change h (optionEquivLeft ℚ σ (X none)) = g (X none)
      rw [optionEquivLeft_X_none]
      simp [h,g]
    | some i =>
      change h (optionEquivLeft ℚ σ (X (some i))) = g (X (some i))
      rw [optionEquivLeft_X_some]
      simp [h,g,f]
  have H := congrArg (fun e : MvPolynomial (Option σ) ℚ →ₐ[ℚ] ℂ => e P) he
  have hh : h (optionEquivLeft ℚ σ P) = g P := H
  rw [specializeRationalSlice,Polynomial.eval_map]
  exact hh

theorem eval_rational_sheared_axis_slice {σ : Type*} (u : σ→ℚ)
    (P : MvPolynomial (Option σ) ℚ) (t : σ→ℂ) (z : ℂ) :
    (specializeRationalSlice (optionEquivLeft ℚ σ (axisShear u P)) t).eval z =
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun o => o.elim z (fun i => t i+(u i:ℂ)*z)) P :=
  (eval_rational_axis_slice (axisShear u P) t z).trans (eval_axisShear u P t z)

#print axioms eval_rational_sheared_axis_slice
end KiwiLean.P3a
