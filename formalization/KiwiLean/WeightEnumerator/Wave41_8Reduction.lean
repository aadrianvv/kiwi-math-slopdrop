import KiwiLean.WeightEnumerator.Wave41_8Counts
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace KiwiLean.Wave41_8
open scoped BigOperators Classical
noncomputable section

variable {A B U V : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable (F : U → Clause A) (G : V → Clause B)

abbrev selWidth (F : U → Clause A) (G : V → Clause B) (j : SelClauses A B U V) :=
  (selected F G j).width

def comparisonGenerator (b : Bool) :=
  generator (selWidth F G) (fun j => (selected F G j).vars)
    (fun j => (selected F G j).forbidden) (.inl ()) b

def comparisonEnumerator {R : Type*} [CommRing R] (b : Bool) (x : R) : R :=
  rangeEnumerator (selWidth F G) (fun j => (selected F G j).vars)
    (fun j => (selected F G j).forbidden) (.inl ()) b x

theorem comparison_identity {R : Type*} [CommRing R] (x : R) :
    comparisonEnumerator F G false x-comparisonEnumerator F G true x=
      (1-x)*x^(1+Fintype.card (SelVars A B)+Fintype.card (SelClauses A B U V))*
        (∏ j : SelClauses A B U V,x^(2^(selWidth F G j-1)-1)*(1-x^(2^selWidth F G j)))*
        ((satCount F:R)-(satCount G:R)) := by
  unfold comparisonEnumerator
  rw [enum_difference _ _ _ _ (selected_width_pos F G) x]
  congr 1
  refine Eq.trans ?_ (selected_signed_total (R:=R) F G)
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : formulaSat (selected F G) u <;> simp [formulaSat,Clause.sat] at h <;> simp [h,formulaSat,Clause.sat]

theorem equal_at_two_iff :
    comparisonEnumerator F G false (2:ℤ)=comparisonEnumerator F G true (2:ℤ) ↔
      satCount F=satCount G := by
  have H (j : SelClauses A B U V) : (1:ℤ)-2^(2^selWidth F G j)≠0 := by
    have H₀ : 0<2^selWidth F G j := by positivity
    have H₁ : (1:ℤ)<2^(2^selWidth F G j) := one_lt_pow₀ (by norm_num) (by omega)
    omega
  have HP : (∏ j : SelClauses A B U V, (2:ℤ)^(2^(selWidth F G j-1)-1)*(1-2^(2^selWidth F G j)))≠0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => mul_ne_zero (by positivity) (H j))
  have HE := comparison_identity F G (2:ℤ)
  constructor
  · intro h
    rw [h,sub_self] at HE
    have HH : (satCount F:ℤ)-(satCount G:ℤ)=0 := by
      exact (mul_eq_zero.mp HE.symm).resolve_left (mul_ne_zero
        (mul_ne_zero (by norm_num) (by positivity)) HP)
    exact_mod_cast sub_eq_zero.mp HH
  · intro h
    rw [h,sub_self,mul_zero] at HE
    exact sub_eq_zero.mp HE

theorem comparison_eval (b : Bool) (x : ℤ) :
    (comparisonEnumerator F G b (Polynomial.X : Polynomial ℤ)).eval x =
      comparisonEnumerator F G b x := by
  unfold comparisonEnumerator rangeEnumerator
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Polynomial.eval_pow,Polynomial.eval_X]

theorem equal_polynomials_iff :
    comparisonEnumerator F G false (Polynomial.X : Polynomial ℤ)=
      comparisonEnumerator F G true Polynomial.X ↔ satCount F=satCount G := by
  constructor
  · intro h
    have H := congrArg (fun p : Polynomial ℤ => p.eval 2) h
    rw [comparison_eval,comparison_eval] at H
    exact (equal_at_two_iff F G).mp H
  · intro h
    have H := comparison_identity F G (Polynomial.X : Polynomial ℤ)
    rw [h,sub_self,mul_zero] at H
    exact sub_eq_zero.mp H

omit [DecidableEq A] [DecidableEq B] [DecidableEq U] [DecidableEq V] in
theorem comparison_columns_bound (hF : ∀ j,(F j).width≤3) (hG : ∀ j,(G j).width≤3) :
    Fintype.card (Columns (SelVars A B) (selWidth F G)) ≤
      2+2*(Fintype.card (SelVars A B)+Fintype.card (SelClauses A B U V))+
        30*Fintype.card (SelClauses A B U V) := by
  classical
  simp only [Columns,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,Fintype.card_unit,ZMod.card]
  have H : (∑ j : SelClauses A B U V,Fintype.card (Block (Fin (selWidth F G j))))≤
      30*Fintype.card (SelClauses A B U V) := by
    have H (j : SelClauses A B U V) : Fintype.card (Block (Fin (selWidth F G j)))≤30 := by
      rw [←Nat.card_eq_fintype_card,block_card,Fintype.card_fin]
      have h := selected_width_le F G hF hG j
      have HP := Nat.pow_le_pow_right (show 0<2 by decide) h
      change 2^selWidth F G j ≤16 at HP
      omega
    simpa [mul_comm] using Finset.sum_le_sum (s:=(Finset.univ : Finset (SelClauses A B U V)))
      (fun j _ => H j)
  simp only [Fintype.card_sum] at H ⊢
  omega

#print axioms equal_polynomials_iff
#print axioms equal_at_two_iff
#print axioms comparison_columns_bound
end
end KiwiLean.Wave41_8
