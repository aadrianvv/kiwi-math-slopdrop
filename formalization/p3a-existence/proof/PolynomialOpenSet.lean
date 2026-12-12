import PolydiscSliceObstruction
import Mathlib.Algebra.MvPolynomial.Funext
namespace KiwiLean.P3a
open Filter
open scoped Topology

theorem mvPolynomial_eq_zero_of_eventually_eval_zero {σ : Type*}
    (J : MvPolynomial σ ℂ) (z : σ→ℂ)
    (h : ∀ᶠ x in nhds z,MvPolynomial.eval x J=0) :
    J=0 := by
  classical
  have H : {x : σ→ℂ | MvPolynomial.eval x J=0} ∈ nhds z := h
  rw [nhds_pi] at H
  obtain ⟨I,T,hT,ht⟩ := Filter.mem_pi'.mp H
  refine MvPolynomial.funext_set T (fun i => infinite_of_mem_nhds (z i) (hT i)) ?_
  intro x hx
  have hxI : x∈Set.pi (↑I) T := fun i _ => hx i (Set.mem_univ _)
  rw [map_zero]
  exact ht hxI

theorem no_open_family_common_root_with_bezout {σ : Type*}
    (P Q A B : (σ→ℂ)→Polynomial ℂ) (J : MvPolynomial σ ℂ) (hJ : J≠0)
    (t₀ : σ→ℂ) (z : ℂ) (ε : ℝ) (hε : 0<ε)
    (hEval : ContinuousAt (fun t => (P t).eval z) t₀)
    (hLeading : ContinuousAt (fun t => (P t).leadingCoeff) t₀)
    (hN : (P t₀).leadingCoeff≠0)
    (hdeg : ∀ᶠ t in nhds t₀,(P t).natDegree=(P t₀).natDegree)
    (hshared : ∀ᶠ t in nhds t₀, ∀ a, ‖z-a‖<ε → (P t).IsRoot a → (Q t).IsRoot a)
    (hbez : ∀ t, A t*P t+B t*Q t=Polynomial.C (MvPolynomial.eval t J)) :
    ¬(P t₀).IsRoot z := by
  intro hr
  apply hJ
  exact mvPolynomial_eq_zero_of_eventually_eval_zero J t₀
    (persistent_slice_root_forces_zero_certificate P Q A B (fun t => MvPolynomial.eval t J)
      t₀ z ε hε hr hEval hLeading hN hdeg hshared hbez)

#print axioms no_open_family_common_root_with_bezout
end KiwiLean.P3a
