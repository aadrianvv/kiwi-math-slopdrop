import KiwiLean.R405.FiniteValentEnd
import KiwiLean.R405.PolarPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # A cyclic-periodic finite-valent plane lift is affine
The cover is not identified with a separately normalized logarithmic cylinder.
Projection is injective on each fiber of the lifted map because the induced
translation period is nonzero. Its polynomial thus agrees with an affine map
on the genuine infinite arithmetic progression nτ, hence everywhere. -/
namespace KiwiLean.R405
open Set Filter Function Topology Polynomial
open scoped Polynomial

theorem finite_upstairs_fibers {X : Type*} (π : ℂ → X) (F : ℂ → ℂ) (g : X → X)
    {τ σ : ℂ} (hσ : σ≠0)
    (hcover : ∀ z w, π z=π w → ∃ k : ℤ, w=z+(k:ℂ)*τ)
    (hsem : ∀ z, π (F z)=g (π z)) (hsh : ∀ z (k:ℤ), F (z+(k:ℂ)*τ)=F z+(k:ℂ)*σ)
    (hfin : ∀ x, (g ⁻¹' {x}).Finite) :
    ∀ w, (F ⁻¹' {w}).Finite := by
  intro w
  apply (hfin (π w)).of_injOn (f:=π)
  · intro z hz
    change g (π z)=π w
    exact (hsem z).symm.trans (congrArg π hz)
  · intro x hx y hy he
    obtain ⟨k,hk⟩ := hcover x y he
    have H := hsh x k
    rw [← hk,show F x=w from hx,show F y=w from hy] at H
    have H0 : (k:ℂ)*σ=0 := by linear_combination H.symm
    have hk0 := (mul_eq_zero.mp H0).resolve_right hσ
    simpa [hk0] using hk.symm

theorem finite_valent_entire_polynomial {F : ℂ → ℂ} (ha : Differentiable ℂ F)
    (hfin : ∀ w : ℂ, (F ⁻¹' {w}).Finite) :
    ∃ P : ℂ[X], ∀ z, F z=P.eval z := by
  obtain ⟨n,hn⟩ := (finite_valent_affine_and_reciprocal (f:=F)
    (fun z _ => ha.analyticAt z) (fun w => (hfin w).subset inter_subset_right)).2
  have H : AnalyticAt ℂ (fun z:ℂ => z^n*F z⁻¹) 0 := by simpa only [sub_zero,smul_eq_mul] using hn
  obtain ⟨P,_,hP⟩ := polynomial_of_polar_end n ha H (Eventually.of_forall fun _ => rfl)
  exact ⟨P,hP⟩

theorem polynomial_translation_affine {τ σ : ℂ} (hτ : τ≠0) (P : ℂ[X])
    (h : ∀ z, P.eval (z+τ)=P.eval z+σ) :
    ∀ z, P.eval z=(σ/τ)*z+P.eval 0 := by
  have H : ∀ n : ℕ, P.eval ((n:ℂ)*τ)=P.eval 0+(n:ℂ)*σ := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,h,ih,add_mul]
      ring
  let Q : ℂ[X] := C (σ/τ)*X+C (P.eval 0)
  have he : P=Q := by
    apply P.eq_of_infinite_eval_eq
    have hI : Injective (fun n:ℕ => (n:ℂ)*τ) :=
      fun x y hxy => Nat.cast_injective (mul_right_cancel₀ hτ hxy)
    apply (infinite_range_of_injective hI).mono
    rintro z ⟨n,rfl⟩
    change P.eval ((n:ℂ)*τ)=Q.eval ((n:ℂ)*τ)
    rw [H]
    simp only [Q,eval_add,eval_mul,eval_C,eval_X]
    field_simp
    ring
  intro z
  exact (congrArg (fun p : ℂ[X] => p.eval z) he).trans (by simp [Q])

theorem true_cyclic_lift_affine {X : Type*} (π : ℂ → X) (F : ℂ → ℂ) (g : X → X)
    {τ σ : ℂ} (hτ : τ≠0) (hσ : σ≠0) (ha : Differentiable ℂ F)
    (hcover : ∀ z w, π z=π w → ∃ k : ℤ, w=z+(k:ℂ)*τ)
    (hsem : ∀ z, π (F z)=g (π z)) (hsh : ∀ z (k:ℤ), F (z+(k:ℂ)*τ)=F z+(k:ℂ)*σ)
    (hfin : ∀ x, (g ⁻¹' {x}).Finite) :
    ∀ z, F z=(σ/τ)*z+F 0 := by
  obtain ⟨P,hP⟩ := finite_valent_entire_polynomial ha
    (finite_upstairs_fibers π F g hσ hcover hsem hsh hfin)
  have hp (z:ℂ) : P.eval (z+τ)=P.eval z+σ := by simpa [← hP] using hsh z 1
  intro z
  rw [hP z,polynomial_translation_affine hτ P hp z,← hP 0]

#print axioms true_cyclic_lift_affine
end KiwiLean.R405
