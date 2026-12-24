import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Algebra.MvPolynomial.Eval

namespace KiwiLean.P3a
open Polynomial Filter
open scoped Topology

theorem bounded_real_polynomial_nat_is_constant (P : ℝ[X]) (M : ℝ)
    (h : ∀ n : ℕ, |P.eval (n:ℝ)|≤M) : P=Polynomial.C (P.coeff 0) := by
  apply eq_C_of_natDegree_eq_zero
  by_contra hn
  have hd : 0<P.degree := by
    have H := degree_eq_natDegree (show P≠0 by rintro rfl; exact hn rfl)
    rw [H]
    exact WithBot.coe_lt_coe.mpr (Nat.pos_of_ne_zero hn)
  have ht := (Polynomial.abs_tendsto_atTop P hd).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have H := (tendsto_atTop.mp ht) (M+1)
  obtain ⟨n,hn⟩ := H.exists
  have H := h n
  exact (not_le_of_gt (by linarith : M<M+1)) (hn.trans H)

noncomputable def polyLine {σ : Type*} (P : MvPolynomial σ ℝ) (a d : σ→ℝ) : ℝ[X] :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (a i)+Polynomial.C (d i)*X) P

theorem polyLine_eval {σ : Type*} (P : MvPolynomial σ ℝ) (a d : σ→ℝ) (t : ℝ) :
    (polyLine P a d).eval t = MvPolynomial.eval (fun i => a i+d i*t) P := by
  change Polynomial.evalRingHom t (MvPolynomial.eval₂ _ _ P) = _
  rw [MvPolynomial.hom_eval₂]
  have H : (Polynomial.evalRingHom t).comp (Polynomial.C : ℝ→+*ℝ[X]) = RingHom.id ℝ := by
    ext x; simp
  rw [H]
  change MvPolynomial.eval₂ (RingHom.id ℝ) (fun i => (Polynomial.C (a i)+Polynomial.C (d i)*X).eval t) P = _
  simp only [eval_add,eval_C,eval_mul,eval_X]
  rfl

theorem bounded_grid_constant_on_grid {σ : Type*} (P : MvPolynomial σ ℝ)
    (M : ℝ) (h : ∀ x : σ→ℕ, |MvPolynomial.eval (fun i => (x i:ℝ)) P|≤M)
    (x : σ→ℕ) :
    MvPolynomial.eval (fun i => (x i:ℝ)) P = MvPolynomial.eval (fun _ => 0) P := by
  let Q := polyLine P (fun _ => 0) (fun i => x i)
  have H (n : ℕ) : |Q.eval (n:ℝ)|≤M := by
    have h' := h (fun i => x i*n)
    simpa [Q,polyLine_eval] using h'
  have he := bounded_real_polynomial_nat_is_constant Q M H
  have h₀ : Q.eval 0 = MvPolynomial.eval (fun _ => 0) P := by simp [Q,polyLine_eval]
  have h₁ : Q.eval 1 = MvPolynomial.eval (fun i => (x i:ℝ)) P := by simp [Q,polyLine_eval]
  rw [←h₁,←h₀,he,eval_C,eval_C]

#print axioms bounded_grid_constant_on_grid
end KiwiLean.P3a
