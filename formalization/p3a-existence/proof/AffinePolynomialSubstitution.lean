import AffinePolynomialCellMasks
import Mathlib.Algebra.MvPolynomial.Equiv

namespace KiwiLean.P3a
open scoped BigOperators

noncomputable def IntAffine.comp {σ τ : Type*} [Fintype σ]
    (p : IntAffine σ) (q : σ→IntAffine τ) : IntAffine τ where
  slope := fun j => ∑ i,p.slope i*(q i).slope j
  intercept := (∑ i,p.slope i*(q i).intercept)+p.intercept

theorem IntAffine.eval_comp {σ τ : Type*} [Fintype σ] [Fintype τ]
    (p : IntAffine σ) (q : σ→IntAffine τ) (x : τ→ℤ) :
    (p.comp q).eval x = p.eval (fun i => (q i).eval x) := by
  simp only [IntAffine.comp,IntAffine.eval,mul_add,Finset.sum_add_distrib,Finset.mul_sum,
    Finset.sum_mul,←mul_assoc]
  rw [Finset.sum_comm (f:=fun i j => p.slope j * (q j).slope i * x i)]
  ring

noncomputable def IntAffine.toPoly {σ : Type*} [Fintype σ] (p : IntAffine σ) : MvPolynomial σ ℚ :=
  (∑ i,MvPolynomial.C (p.slope i:ℚ)*MvPolynomial.X i)+MvPolynomial.C (p.intercept:ℚ)

theorem IntAffine.eval_toPoly {σ : Type*} [Fintype σ]
    (p : IntAffine σ) (x : σ→ℤ) :
    MvPolynomial.eval (fun i => (x i:ℚ)) p.toPoly = (p.eval x:ℚ) := by
  simp [IntAffine.toPoly,IntAffine.eval]

noncomputable def affinePolyComp {σ τ : Type*} [Fintype τ]
    (P : MvPolynomial σ ℚ) (q : σ→IntAffine τ) : MvPolynomial τ ℚ :=
  MvPolynomial.eval₂ MvPolynomial.C (fun i => (q i).toPoly) P

theorem affinePolyComp_eval {σ τ : Type*} [Fintype τ]
    (P : MvPolynomial σ ℚ) (q : σ→IntAffine τ) (x : τ→ℤ) :
    MvPolynomial.eval (fun i => (x i:ℚ)) (affinePolyComp P q) =
      MvPolynomial.eval (fun i => ((q i).eval x:ℚ)) P := by
  rw [affinePolyComp,MvPolynomial.hom_eval₂]
  have H : (MvPolynomial.eval (fun i => (x i:ℚ))).comp MvPolynomial.C = RingHom.id ℚ := by
    ext a
    simp
  rw [H]
  simp only [IntAffine.eval_toPoly]
  rfl

theorem optionPolynomial_eval_specialize {σ : Type*}
    (P : MvPolynomial (Option σ) ℚ) (v : σ→ℚ) (z : ℚ) :
    (((MvPolynomial.optionEquivLeft ℚ σ) P).map (MvPolynomial.eval v)).eval z =
      MvPolynomial.eval (fun o => o.elim z v) P := by
  let f : MvPolynomial σ ℚ →ₐ[ℚ] ℚ := MvPolynomial.aeval v
  let h : Polynomial (MvPolynomial σ ℚ) →ₐ[ℚ] ℚ :=
    { toRingHom := Polynomial.eval₂RingHom f.toRingHom z
      commutes' := fun c => by simp [f] }
  have H : h.comp (MvPolynomial.optionEquivLeft ℚ σ).toAlgHom =
      MvPolynomial.aeval (fun o => o.elim z v) := by
    apply MvPolynomial.algHom_ext
    intro o
    cases o <;> simp [h,f,MvPolynomial.optionEquivLeft_X_none,MvPolynomial.optionEquivLeft_X_some]
  rw [Polynomial.eval_map]
  exact AlgHom.congr_fun H P

#print axioms affinePolyComp_eval
#print axioms optionPolynomial_eval_specialize
end KiwiLean.P3a
