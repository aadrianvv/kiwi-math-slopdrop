import KiwiLean.R001.FiniteCalculus
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Periodic

/-! Discrete integration with independent periods on the coefficients.
The checked rule applies to every degree, not just the leading term. -/
namespace KiwiLean.R001
open Finset Polynomial
noncomputable section

def closedPrefix (h : ℚ) (k : ℕ) : Finset ℕ := range (slicePrefixLength h 1 0 k)

theorem mem_closedPrefix (h : ℚ) (hh : 0 ≤ h) (k a : ℕ) :
    a ∈ closedPrefix h k ↔ (a:ℚ) ≤ h*k := by
  simpa only [closedPrefix,Nat.cast_one,Nat.cast_zero,one_mul,add_zero] using
    mem_slicePrefixLength h hh 1 0 k a (by decide)

theorem residue_prefix_partition {A : Type*} [AddCommMonoid A]
    (h : ℚ) (hh : 0 ≤ h) (s k : ℕ) (hs : 0 < s) (f : ℕ → A) :
    ∑ a ∈ closedPrefix h k, f a =
      ∑ r ∈ range s, ∑ q ∈ range (slicePrefixLength h s r k), f (s*q+r) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun a ↦ ⟨a%s,a/s⟩) (fun x ↦ s*x.2+x.1) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have hr := Nat.mod_lt a hs
    rw [Finset.mem_sigma]
    refine ⟨mem_range.mpr hr,(mem_slicePrefixLength h hh s (a%s) k (a/s) hr).mpr ?_⟩
    rw [← Nat.cast_mul,← Nat.cast_add,Nat.div_add_mod]
    exact (mem_closedPrefix h hh k a).mp ha
  · rintro ⟨r,q⟩ hmem
    obtain ⟨hr,hq⟩ := Finset.mem_sigma.mp hmem
    have hval := (mem_slicePrefixLength h hh s r k q (mem_range.mp hr)).mp hq
    exact (mem_closedPrefix h hh k _).mpr (by exact_mod_cast hval)
  · intro a _
    exact Nat.div_add_mod a s
  · rintro ⟨r,q⟩ hmem
    have hr : r<s := mem_range.mp (Finset.mem_sigma.mp hmem).1
    simp [Nat.mul_add_div hs,Nat.mod_eq_of_lt hr,Nat.div_eq_of_lt hr]
  · intro a _
    rw [Nat.div_add_mod]

/-- Integrating one periodically weighted power raises the degree by at
most one, and that new top coefficient is constant. -/
theorem integrate_periodic_term (h : ℚ) (hh : 0 < h) (e s : ℕ) (hs : 0 < s)
    (F : ℕ → ℚ) (hF : Function.Periodic F s) :
    ∃ (E : ℤ → ℚ[X]) (A : ℚ),
      (∀ k : ℕ, (E k).eval (k:ℚ) = ∑ n ∈ closedPrefix h k, F n*(n:ℚ)^e) ∧
      (∀ t : ℤ, (∃ z : ℤ, h*t/(s:ℚ) = (z:ℚ)) → Function.Periodic E t) ∧
      ∀ k : ℤ, (E k).natDegree ≤ e+1 ∧ (E k).coeff (e+1) = A := by
  classical
  let P (r : ℕ) : ℚ[X] := C (F r)*(C (s:ℚ)*X+C (r:ℚ))^e
  have hp (r : ℕ) : (P r).natDegree ≤ e := by
    have hs' : (s:ℚ) ≠ 0 := by exact_mod_cast hs.ne'
    change _ ≤ e
    unfold P
    apply natDegree_mul_le.trans
    rw [natDegree_C,natDegree_pow,natDegree_linear hs',mul_one,zero_add]
  let w (r : ℕ) : ℤ → ℚ[X] := if hr : r<s then
      (one_residue_finite_calculus h hh s r e hr (P r) (hp r)).choose else fun _ ↦ 0
  have hw (r : ℕ) (hr : r<s) :
      (∀ k : ℕ, (w r k).eval (k:ℚ) =
        ∑ j ∈ range (slicePrefixLength h s r k), (P r).eval (j:ℚ)) ∧
      (∀ t : ℤ, (∃ z : ℤ, h*t/(s:ℚ) = (z:ℚ)) → Function.Periodic (w r) t) ∧
      (∀ k : ℤ, (w r k).natDegree ≤ e+1 ∧ (w r k).coeff (e+1) =
        (P r).coeff e * ((h/(s:ℚ))^(e+1)/(e+1:ℕ))) := by
    simpa only [w,dite_eq_left hr] using
      (one_residue_finite_calculus h hh s r e hr (P r) (hp r)).choose_spec
  let E (k : ℤ) := ∑ r ∈ range s, w r k
  let A := ∑ r ∈ range s, (P r).coeff e * ((h/(s:ℚ))^(e+1)/(e+1:ℕ))
  refine ⟨E,A,?_,?_,?_⟩
  · intro k
    rw [residue_prefix_partition h hh.le s k hs]
    unfold E
    rw [eval_finsetSum]
    apply Finset.sum_congr rfl
    intro r hr
    have hr' := mem_range.mp hr
    rw [(hw r hr').1 k]
    apply Finset.sum_congr rfl
    intro q _
    have hphase : F (s*q+r) = F r := by
      rw [← hF.map_mod_nat (s*q+r),Nat.mul_add_mod,Nat.mod_eq_of_lt hr']
    simp [P,eval_mul,eval_add,eval_pow,eval_C,eval_X,Nat.cast_add,Nat.cast_mul,hphase]
  · intro t ht k
    unfold E
    exact Finset.sum_congr rfl (fun r hr ↦ (hw r (mem_range.mp hr)).2.1 t ht k)
  · intro k
    constructor
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      change (∑ r ∈ range s, w r k).coeff j = 0
      rw [finsetSum_coeff]
      apply sum_eq_zero
      intro r hr
      exact coeff_eq_zero_of_natDegree_lt (((hw r (mem_range.mp hr)).2.2 k).1.trans_lt hj)
    · change (∑ r ∈ range s, w r k).coeff (e+1) = A
      rw [finsetSum_coeff]
      exact Finset.sum_congr rfl (fun r hr ↦ ((hw r (mem_range.mp hr)).2.2 k).2)

/-- Finite calculus with independent periods. Only input terms of degree
at least j can induce a period at output degree j. -/
theorem integrate_periodic_profile (h : ℚ) (hh : 0 < h) (d : ℕ)
    (F : ℕ → ℕ → ℚ) (s : ℕ → ℕ)
    (hs : ∀ i ≤ d, 0 < s i ∧ Function.Periodic (F i) (s i)) :
    ∃ (E : ℤ → ℚ[X]) (A : ℚ),
      (∀ k : ℕ, (E k).eval (k:ℚ) =
        ∑ n ∈ closedPrefix h k, ∑ i ∈ range (d+1), F i n*(n:ℚ)^i) ∧
      (∀ k : ℤ, (E k).natDegree ≤ d+1 ∧ (E k).coeff (d+1) = A) ∧
      ∀ j ≤ d, ∀ t : ℤ, (∀ i, j ≤ i → i ≤ d → ∃ z : ℤ, h*t/(s i:ℚ) = (z:ℚ)) →
        Function.Periodic (fun k : ℤ ↦ (E k).coeff j) t := by
  classical
  have spec (i : ℕ) (hi : i≤d) :=
    integrate_periodic_term h hh i (s i) (hs i hi).1 (F i) (hs i hi).2
  let w (i : ℕ) : ℤ → ℚ[X] := if hi : i≤d then (spec i hi).choose else fun _ ↦ 0
  have hw (i : ℕ) (hi : i≤d) :
      ∃ A : ℚ,
        (∀ k : ℕ, (w i k).eval (k:ℚ) = ∑ n ∈ closedPrefix h k, F i n*(n:ℚ)^i) ∧
        (∀ t : ℤ, (∃ z : ℤ, h*t/(s i:ℚ) = (z:ℚ)) → Function.Periodic (w i) t) ∧
        ∀ k : ℤ, (w i k).natDegree ≤ i+1 ∧ (w i k).coeff (i+1) = A := by
    simpa only [w,dite_eq_left hi] using (spec i hi).choose_spec
  let E (k : ℤ) := ∑ i ∈ range (d+1), w i k
  obtain ⟨A,_,_,htop⟩ := hw d le_rfl
  refine ⟨E,A,?_,?_,?_⟩
  · intro k
    rw [sum_comm]
    unfold E
    rw [eval_finsetSum]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨_,hval,_,_⟩ := hw i (by have := mem_range.mp hi; omega)
    exact hval k
  · intro k
    have deg (i) (hi : i ∈ range (d+1)) : (w i k).natDegree ≤ i+1 := by
      obtain ⟨_,_,_,h⟩ := hw i (by have := mem_range.mp hi; omega)
      exact (h k).1
    constructor
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [show (E k).coeff j = _ from finsetSum_coeff ..]
      exact sum_eq_zero fun i hi ↦ coeff_eq_zero_of_natDegree_lt ((deg i hi).trans_lt
        (by have := mem_range.mp hi; omega))
    · rw [show (E k).coeff (d+1) = _ from finsetSum_coeff ..,Finset.sum_eq_single d]
      · exact (htop k).2
      · intro i hi hne
        exact coeff_eq_zero_of_natDegree_lt ((deg i hi).trans_lt (by have := mem_range.mp hi; omega))
      · intro h
        exact False.elim (h (mem_range.mpr (by omega)))
  · intro j hj t hshift k
    change (E (k+t)).coeff j = (E k).coeff j
    rw [show (E (k+t)).coeff j = _ from finsetSum_coeff ..,
      show (E k).coeff j = _ from finsetSum_coeff ..]
    apply Finset.sum_congr rfl
    intro i hi
    have hid : i ≤ d := by have := mem_range.mp hi; omega
    obtain ⟨_,_,hperiod,hdeg⟩ := hw i hid
    by_cases hji : j ≤ i
    · exact congrArg (fun P : ℚ[X] ↦ P.coeff j) (hperiod t (hshift i hji hid) k)
    · by_cases he : j=i+1
      · rw [he,(hdeg (k+t)).2,(hdeg k).2]
      · rw [coeff_eq_zero_of_natDegree_lt ((hdeg (k+t)).1.trans_lt (by omega)),
          coeff_eq_zero_of_natDegree_lt ((hdeg k).1.trans_lt (by omega))]

/-- If the leading input coefficient is constant, only its fractional cutoff
can contribute a fluctuation to the next coefficient of the discrete integral. -/
theorem integrate_const_top_phase (h : ℚ) (hh : 0 < h) (d : ℕ) (A : ℚ)
    (F : ℕ → ℕ → ℚ) (s : ℕ → ℕ)
    (hs : ∀ i ≤ d, 0 < s i ∧ Function.Periodic (F i) (s i)) :
    ∃ (E : ℤ → ℚ[X]),
      (∀ k : ℕ, (E k).eval (k:ℚ) =
        ∑ n ∈ closedPrefix h k, (A*(n:ℚ)^(d+1) +
          ∑ i ∈ range (d+1), F i n*(n:ℚ)^i)) ∧
      (∀ k : ℤ, (E k).natDegree ≤ d+2 ∧
        (E k).coeff (d+2) = A*(h^(d+2)/(d+2:ℕ))) ∧
      (∀ k k₀ : ℤ, (E k).coeff (d+1) - (E k₀).coeff (d+1) =
        A*h^(d+1)*(Int.fract (h*k₀) - Int.fract (h*k))) ∧
      ∀ t : ℤ, (∃ z : ℤ, h*t = (z:ℚ)) →
        (∀ i ≤ d, ∃ z : ℤ, h*t/(s i:ℚ) = (z:ℚ)) →
        Function.Periodic E t := by
  obtain ⟨L,B,hL,hLd,hLp⟩ := integrate_periodic_profile h hh d F s hs
  have hp : (C A*X^(d+1) : ℚ[X]).natDegree ≤ d+1 := by
    exact natDegree_mul_le.trans (by simp)
  have hc : (C A*X^(d+1) : ℚ[X]).coeff (d+1) = A := by
    rw [coeff_C_mul,coeff_X_pow_self,mul_one]
  obtain ⟨H,hH,hHp,hHd,hHphase⟩ :=
    one_residue_finite_calculus_with_phase h hh 1 0 (d+1) (by decide)
      (C A*X^(d+1)) hp
  refine ⟨fun k ↦ H k + L k,?_,?_,?_,?_⟩
  · intro k
    rw [eval_add,hH,hL,Finset.sum_add_distrib]
    congr 1
    change (∑ n ∈ closedPrefix h k, (C A*X^(d+1)).eval (n:ℚ)) = _
    simp only [eval_mul,eval_C,eval_pow,eval_X]
  · intro k
    have hz : (L k).coeff (d+2) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((hLd k).1.trans_lt (by omega))
    refine ⟨(natDegree_add_le _ _).trans (max_le (hHd k).1 ((hLd k).1.trans (by omega))),?_⟩
    rw [coeff_add,hz,add_zero,(hHd k).2,hc,Nat.cast_one,div_one]
  · intro k k₀
    rw [coeff_add,coeff_add,(hLd k).2,(hLd k₀).2,add_sub_add_right_eq_sub]
    simpa only [hc,slicePhase,Nat.cast_zero,sub_zero,Nat.cast_one,div_one] using hHphase k k₀
  · intro t ht hs' k
    change H (k+t) + L (k+t) = H k + L k
    have hh' : H (k+t) = H k := hHp t (by simpa using ht) k
    rw [hh']
    congr 1
    ext j
    by_cases hj : j ≤ d
    · exact hLp j hj t (fun i _ hi ↦ hs' i hi) k
    · by_cases he : j = d+1
      · rw [he,(hLd (k+t)).2,(hLd k).2]
      · have hb : d+1 < j := by omega
        rw [coeff_eq_zero_of_natDegree_lt ((hLd (k+t)).1.trans_lt hb),
          coeff_eq_zero_of_natDegree_lt ((hLd k).1.trans_lt hb)]

#print axioms integrate_const_top_phase
#print axioms integrate_periodic_profile
end
end KiwiLean.R001
