import KiwiLean.R405.RationalSphereCharts
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! # A genuine local inverse of the original rational sphere map off finitely many values
All exceptional values are supplied by the numerator and denominator:
infinity, the actual image of infinity, and the images of roots of the
Wronskian. Nonvanishing of that polynomial follows without a separability
axiom by the original finite fibers and the complex mean-value theorem.
-/
namespace KiwiLean.R405
open Set Filter Function Metric Topology Complex Polynomial
open scoped OnePoint Polynomial
noncomputable section

def rationalWronskian (P Q:ℂ[X]):ℂ[X]:=P.derivative*Q-P*Q.derivative

theorem affine_derivative_read (P Q:ℂ[X]) {z:ℂ} (nz:Q.eval z≠0) :
    HasStrictDerivAt (fun t:ℂ=>P.eval t/Q.eval t) ((rationalWronskian P Q).eval z/(Q.eval z)^2) z := by
  unfold rationalWronskian
  rw [eval_sub,eval_mul,eval_mul]
  exact (P.hasStrictDerivAt z).fun_div (Q.hasStrictDerivAt z) nz

theorem wronskian_nonzero_of_nonconstant (P Q:ℂ[X]) (hQ:Q≠0) (hP:∀c:ℂ,P≠Polynomial.C c*Q) :
    rationalWronskian P Q≠0 := by
  intro wz
  obtain ⟨z,hz⟩:=(finite_setOfPred_isRoot hQ).exists_notMem
  let g:=fun t:ℂ=>P.eval t/Q.eval t
  have H:∀ᶠ t in 𝓝 z,Q.eval t≠0 := (Q.hasDerivAt z).continuousAt.eventually_ne (show Q.eval z≠0 from hz)
  obtain ⟨r,rp,inside⟩:=Metric.mem_nhds_iff.mp H
  have zero : EqOn (deriv g) 0 (ball z r) := by
    intro w hw
    have nd:= (affine_derivative_read P Q (inside hw)).hasDerivAt.deriv
    simpa only [g,wz,eval_zero,zero_div,Pi.zero_apply] using nd
  obtain ⟨c,constant⟩:=isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
    (fun w hw=>(affine_derivative_read P Q (inside hw)).hasDerivAt.differentiableAt.differentiableWithinAt) zero
  have B : (fun t:ℂ=>projectiveValue (P.eval t) (Q.eval t)) ⁻¹' {(c:OnePoint ℂ)}∈𝓝 z := by
    filter_upwards [Metric.ball_mem_nhds z rp] with w hw
    change projectiveValue (P.eval w) (Q.eval w)=(c:OnePoint ℂ)
    simpa only [projectiveValue,ite_eq_right (inside hw),OnePoint.coe_eq_coe] using constant w hw
  exact infinite_of_mem_nhds z B (affine_rational_finite P Q hQ hP c)

theorem rational_generic_local_inverse (n:ℕ) (P Q:ℂ[X]) (hQ:Q≠0) (hP:∀c:ℂ,P≠Polynomial.C c*Q) :
    ∃ B:Set (OnePoint ℂ), B.Finite ∧
    ∀z,sphereRational n P Q z∉B → ∃L:OnePoint ℂ→OnePoint ℂ,∀ᶠ w in 𝓝 z,L (sphereRational n P Q w)=w := by
  classical
  let f:=sphereRational n P Q
  let W:=rationalWronskian P Q
  let bad:Set (OnePoint ℂ):= f '' (((↑):ℂ→OnePoint ℂ) '' {z | W.IsRoot z})
  let B:=insert ∞ (insert (f ∞) bad)
  have fb:bad.Finite:=((finite_setOfPred_isRoot (wronskian_nonzero_of_nonconstant P Q hQ hP)).image
      ((↑):ℂ→OnePoint ℂ)).image f
  have fB:B.Finite:=(fb.insert _).insert _
  refine ⟨B,fB,?_⟩
  intro a ha
  cases a using OnePoint.rec with
  | infty=>exact (ha (mem_insert_of_mem _ (mem_insert _ _))).elim
  | coe z=>
    have nz:Q.eval z≠0:=by
      intro ez
      apply ha
      change f (z:OnePoint ℂ)∈B
      rw [show f (z:OnePoint ℂ)=∞ by simp [f,sphereRational,projectiveValue,ez]]
      exact mem_insert _ _
    have nw:W.eval z≠0:=fun v=>ha (mem_insert_of_mem _ (mem_insert_of_mem _ ⟨_,⟨z,v,rfl⟩,rfl⟩))
    let g:=fun t:ℂ=>P.eval t/Q.eval t
    let d:=W.eval z/(Q.eval z)^2
    have sd:HasStrictDerivAt g d z:=affine_derivative_read P Q nz
    have nd:d≠0:=div_ne_zero nw (pow_ne_zero _ nz)
    let v:=sd.localInverse g d z nd
    let L (w:OnePoint ℂ) :OnePoint ℂ:=w.elim ∞ (fun t=>(v t:ℂ))
    refine ⟨L,?_⟩
    rw [←OnePoint.isOpenEmbedding_coe.map_nhds_eq z]
    change ∀ᶠ (t:ℂ) in 𝓝 z,L (f (t:OnePoint ℂ))=(t:OnePoint ℂ)
    filter_upwards [sd.eventually_left_inverse nd,(Q.hasDerivAt z).continuousAt.eventually_ne nz] with t ht ht'
    change L (projectiveValue (P.eval t) (Q.eval t))=(t:OnePoint ℂ)
    simpa only [L,projectiveValue,ite_eq_right ht',OnePoint.elim_some,OnePoint.coe_eq_coe] using ht

#print axioms wronskian_nonzero_of_nonconstant
#print axioms rational_generic_local_inverse
end
end KiwiLean.R405
