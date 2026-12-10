import KiwiLean.Wave10_3Frequent
import KiwiLean.Wave10_3Atoms
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! Wave 10.3: outside-span branch of the one-row vanishing estimate. -/
namespace KiwiLean.Wave10_3Outside
open Finset KiwiLean.Wave10_3Atoms KiwiLean.Wave10_3Frequent KiwiLean.Wave10_3Mixing

variable {F V J A : Type*} [Field F] [Fintype F] [Fintype J] [DecidableEq J]
    [Fintype A] [AddCommGroup V] [Module F V] [DecidableEq V]

omit [DecidableEq V] in
/-- One genuine outside direction makes the probability of landing inside
the span at most a single atom cap. -/
theorem rare_sum_in_span_bound (W : Submodule F V) [DecidablePred (· ∈ W)] (q : J → V) (j : J) (hj : q j ∉ W)
    (w : J → F → ℝ) (wn : ∀ i x, 0 ≤ w i x) (wp : ∀ i, ∑ x, w i x = 1)
    (η : ℝ) (ηn : 0 ≤ η) (wa : ∀ i x, w i x ≤ η) :
    (∑ x : J → F, if (∑ i, x i • q i) ∈ W then ∏ i, w i (x i) else 0) ≤ η := by
  classical
  let qp (i : J) := W.mkQ (q i)
  have hj' : qp j ≠ 0 := by
    simpa [qp, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hj
  have H : LinearIndepOn F qp ({j} : Set J) := (linearIndepOn_singleton_iff F).mpr hj'
  have H'' : LinearIndepOn F qp ((↑({j} : Finset J)) : Set J) := by
    simpa only [Finset.coe_singleton] using H
  have H' : LinearIndependent F (fun i : ↥({j} : Finset J) => qp i.val) := H''
  have he (x : J → F) : (∑ i, x i • qp i) = 0 ↔ (∑ i, x i • q i) ∈ W := by
    rw [show (∑ i, x i • qp i) = W.mkQ (∑ i, x i • q i) by simp [qp,map_sum]]
    exact Submodule.Quotient.mk_eq_zero W
  simpa only [he,card_singleton,pow_one] using (linear_zero_upper_bound {j} qp H' w wn wp η ηn wa)

/-- Point masses bounded by M inside the frequent span remain bounded by
ηM after adding independent rare directions, if any rare direction leaves
that span. -/
theorem outside_span_mixing_bound (W : Submodule F V) (q : J → V) (j : J) (hj : q j ∉ W)
    (u : A → ℝ) (f : A → W)
    (w : J → F → ℝ) (wn : ∀ i x, 0 ≤ w i x) (wp : ∀ i, ∑ x, w i x = 1)
    (η : ℝ) (ηn : 0 ≤ η) (wa : ∀ i x, w i x ≤ η)
    (M : ℝ) (M0 : 0 ≤ M) (hM : ∀ z : W, pushMass u f z ≤ M) :
    (∑ z : A×(J → F),
      if (f z.1 : V) + (∑ i, z.2 i • q i) = 0 then u z.1 * (∏ i, w i (z.2 i)) else 0)
      ≤ M*η := by
  classical
  let g (x : J → F) := ∑ i, x i • q i
  have elig (a : A) (x : J → F) (h : (f a : V) + g x = 0) : g x ∈ W := by
    have H := eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using h : g x + (f a : V) = 0)
    rw [H]
    exact W.neg_mem (f a).property
  have hm (x : J → F) : pushMass u (fun a => (f a : V)) (-g x) ≤ M := by
    by_cases h : -g x ∈ W
    · have H : pushMass u (fun a => (f a : V)) (-g x) = pushMass u f ⟨-g x,h⟩ := by
        unfold pushMass
        apply sum_congr rfl
        intro a _
        simp [Subtype.ext_iff]
      exact H.le.trans (hM _)
    · have H : pushMass u (fun a => (f a : V)) (-g x) = 0 := by
        unfold pushMass
        have hn (a : A) : (f a : V) ≠ -g x := fun H => h (H ▸ (f a).property)
        simp [hn]
      exact H.le.trans M0
  exact (conditional_cancellation_bound u (fun x : J → F => ∏ i, w i (x i))
      (fun a => (f a : V)) g (fun x => g x ∈ W)
      (fun x => prod_nonneg (fun i _ => wn i (x i))) elig M hm).trans
    (mul_le_mul_of_nonneg_left (rare_sum_in_span_bound W q j hj w wn wp η ηn wa) M0)

omit [Fintype F] in
/-- A point-mass bound on a subspace also holds after viewing that law in the
ambient space and adding an arbitrary independent shift. -/
theorem arbitrary_shift_mixing_bound {K : Type*} [Fintype K]
    (W : Submodule F V) (u : A → ℝ) (f : A → W)
    (w : K → ℝ) (g : K → V) (wn : ∀ i, 0 ≤ w i) (wp : ∑ i, w i = 1)
    (M : ℝ) (M0 : 0 ≤ M) (hM : ∀ z : W, pushMass u f z ≤ M) :
    (∑ z : A×K, if (f z.1 : V) + g z.2 = 0 then u z.1*w z.2 else 0) ≤ M := by
  classical
  have hm (x : K) : pushMass u (fun a => (f a : V)) (-g x) ≤ M := by
    by_cases h : -g x ∈ W
    · have H : pushMass u (fun a => (f a : V)) (-g x) = pushMass u f ⟨-g x,h⟩ := by
        unfold pushMass
        apply sum_congr rfl
        intro a _
        simp [Subtype.ext_iff]
      exact H.le.trans (hM _)
    · have H : pushMass u (fun a => (f a : V)) (-g x) = 0 := by
        unfold pushMass
        have hn (a : A) : (f a : V) ≠ -g x := fun H => h (H ▸ (f a).property)
        simp [hn]
      exact H.le.trans M0
  have H := conditional_cancellation_bound u w (fun a => (f a : V)) g (fun _ => True)
      wn (fun _ _ _ => trivial) M hm
  simpa only [ite_true,wp,mul_one] using H

#print axioms arbitrary_shift_mixing_bound
#print axioms outside_span_mixing_bound
end KiwiLean.Wave10_3Outside
