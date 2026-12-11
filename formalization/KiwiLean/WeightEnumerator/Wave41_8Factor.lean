import KiwiLean.WeightEnumerator.Wave41_8Filter
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace KiwiLean.Wave41_8
open scoped BigOperators

def signBit {R : Type*} [CommRing R] (b : Bit) : R := if b=0 then 1 else -1

theorem signBit_add {R : Type*} [CommRing R] (a b : Bit) :
    (signBit (a+b):R) = signBit a * signBit b := by
  rcases bit_zero_or_one a with rfl|rfl <;> rcases bit_zero_or_one b with rfl|rfl <;>
    simp [signBit,show (1:Bit)≠0 by decide,show (1:Bit)+1=0 by decide]

theorem signBit_sum {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → Bit) :
    (signBit (∑ i∈s,f i):R) = ∏ i∈s,signBit (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signBit]
  | insert j t hj ih => rw [Finset.sum_insert hj,Finset.prod_insert hj,signBit_add,ih]

theorem bit_power_sub {R : Type*} [CommRing R] (x : R) (b : Bit) :
    x^b.val-x^(b+1).val=(1-x)*signBit b := by
  rcases bit_zero_or_one b with rfl|rfl
  · rw [show (0:Bit).val=0 by decide,show (0+1:Bit).val=1 by decide]
    simp [signBit]
  · rw [show (1:Bit).val=1 by decide,show (1+1:Bit).val=0 by decide]
    simp [signBit,show (1:Bit)≠0 by decide]

theorem pow_finset_sum {R ι : Type*} [CommMonoid R] (x : R) (s : Finset ι) (f : ι → ℕ) :
    x^(∑ j∈s,f j)=∏ j∈s,x^(f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h IH => rw [Finset.sum_insert h,Finset.prod_insert h,pow_add,IH]

variable {ι J R : Type*} [Fintype ι] [Fintype J] [DecidableEq J] [CommRing R]

theorem all_clause_filters
    (width : J → ℕ) (hw : ∀ j, 0<width j)
    (falseWord : ∀ j, Mask (Fin (width j))) (readWord : ι → ∀ j, Mask (Fin (width j)))
    (sel : ι → Bit) (x : R) (r : ℕ) :
    (∑ u : ι, ∑ y : Mask J,
      x^(r+∑ j : J,weight (clauseEval (falseWord j) (readWord u j) 1 (y j))) *
        (x^(sel u+∑ j : J,y j).val-x^(sel u+(∑ j : J,y j)+1).val)) =
    (1-x)*x^r*(∏ j : J,x^(2^(width j-1)-1)*(1-x^(2^width j)))*
      (∑ u : ι, if ∀ j,readWord u j≠falseWord j then signBit (sel u) else 0) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have E (y : Mask J) :
      x^(r+∑ j : J,weight (clauseEval (falseWord j) (readWord u j) 1 (y j))) *
        (x^(sel u+∑ j : J,y j).val-x^(sel u+(∑ j : J,y j)+1).val) =
      (1-x)*x^r*signBit (sel u)*
        ∏ j : J,signBit (y j)*x^(weight (clauseEval (falseWord j) (readWord u j) 1 (y j))) := by
    rw [bit_power_sub,signBit_add,signBit_sum,pow_add,pow_finset_sum,Finset.prod_mul_distrib]
    ring
  simp_rw [E,←Finset.mul_sum]
  have HE :
    (∑ y : Mask J, ∏ j : J,signBit (y j)*x^(weight (clauseEval (falseWord j) (readWord u j) 1 (y j)))) =
      ∏ j : J, ∑ y : Bit,signBit y*x^(weight (clauseEval (falseWord j) (readWord u j) 1 y)) := by
    symm
    exact Fintype.prod_sum _
  rw [HE]
  have Hj (j : J) :
      (∑ y : Bit,signBit y*x^(weight (clauseEval (falseWord j) (readWord u j) 1 y))) =
      if readWord u j=falseWord j then 0 else x^(2^(width j-1)-1)*(1-x^(2^width j)) := by
    let : Nonempty (Fin (width j)) := ⟨⟨0,hw j⟩⟩
    simpa [signBit] using signed_clause_filter (falseWord j) (readWord u j) x
  simp_rw [Hj]
  by_cases hu : ∀ j,readWord u j≠falseWord j
  · simp only [ite_eq_right (hu _),ite_eq_left hu]
    ring
  · obtain ⟨j,hj⟩ := not_forall.mp hu
    have Hzero :
      (∏ j : J, if readWord u j=falseWord j then 0 else x^(2^(width j-1)-1)*(1-x^(2^width j)))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [not_not.mp hj])
    rw [Hzero,ite_eq_right hu,mul_zero,mul_zero]

#print axioms all_clause_filters
end KiwiLean.Wave41_8
