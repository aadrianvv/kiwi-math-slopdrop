import NearbyPolynomialRoot
namespace KiwiLean.P3a
open Polynomial Filter
open scoped Topology

/-- A slice Bézout identity with a nonlocally-zero right side rules out
a persistent root in any region where the two polynomials share all roots. -/
theorem persistent_slice_root_forces_zero_certificate {T : Type*} [TopologicalSpace T]
    (P Q A B : T→ℂ[X]) (J : T→ℂ) (t₀ : T) (z : ℂ)
    (ε : ℝ) (hε : 0<ε)
    (hroot : (P t₀).IsRoot z)
    (hEval : ContinuousAt (fun t => (P t).eval z) t₀)
    (hLeading : ContinuousAt (fun t => (P t).leadingCoeff) t₀)
    (hN : (P t₀).leadingCoeff≠0)
    (hdeg : ∀ᶠ t in nhds t₀,(P t).natDegree=(P t₀).natDegree)
    (hshared : ∀ᶠ t in nhds t₀, ∀ a, ‖z-a‖<ε → (P t).IsRoot a → (Q t).IsRoot a)
    (hbez : ∀ t, A t*P t+B t*Q t=C (J t)) :
    ∀ᶠ t in nhds t₀, J t=0 := by
  filter_upwards [eventually_family_has_near_root P t₀ z hroot ε hε hEval hLeading hN hdeg,hshared]
    with t ht hs
  obtain ⟨a,ha,haε⟩ := ht
  have hQ := hs a haε ha
  have H := congrArg (eval a) (hbez t)
  rw [eval_add,eval_mul,eval_mul,eval_C,show (P t).eval a=0 from ha,show (Q t).eval a=0 from hQ,
    mul_zero,mul_zero,add_zero] at H
  exact H.symm

#print axioms persistent_slice_root_forces_zero_certificate
end KiwiLean.P3a
