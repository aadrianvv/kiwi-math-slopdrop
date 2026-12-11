import KiwiLean.WeightEnumerator.Wave41_8Code

namespace KiwiLean.Wave41_8
open scoped BigOperators
noncomputable section

variable {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing R]

variable (w : J → ℕ) (vars : ∀ j,Fin (w j) → I)
variable (f : ∀ j,Mask (Fin (w j))) (i : I)

def rangeEnumerator (g : Bool) (x : R) : R := by
  classical
  exact ∑ c : ↥(generator w vars f i g).range,x^(weight c.val)

theorem rangeEnumerator_eq_sum (g : Bool) (x : R) :
    rangeEnumerator w vars f i g x = ∑ m : Msg I J,x^(weight (codeword w vars f i g m)) := by
  classical
  unfold rangeEnumerator
  let e := Equiv.ofInjective (codeword w vars f i g) (codeword_inj w vars f i g)
  exact (Fintype.sum_equiv e (fun m => x^(weight (codeword w vars f i g m))) (fun c => x^(weight c.val))
    (fun m => rfl)).symm

theorem bit_sum {R : Type*} [AddCommMonoid R] (f : Bit → R) :
    ∑ y : Bit,f y = f 0+f 1 := by
  have H : (Finset.univ : Finset Bit) = {0,1} := by decide
  classical
  rw [H,Finset.sum_insert (by decide),Finset.sum_singleton]

omit [DecidableEq I] [DecidableEq J] in
theorem base_weight_ones (u : Mask I) (y : Mask J) :
    weight (baseColumns ((1:Bit),u,y))=1+Fintype.card I+Fintype.card J := by
  have H := weight_base_one (Sum.elim u y)
  simp only [Fintype.card_sum] at H
  exact (by simpa [baseColumns,bitConcat,add_assoc] using H)

theorem enum_difference (hw : ∀ j,0<w j) (x : R) :
    rangeEnumerator w vars f i false x-rangeEnumerator w vars f i true x =
      (1-x)*x^(1+Fintype.card I+Fintype.card J)*
        (∏ j : J,x^(2^(w j-1)-1)*(1-x^(2^w j)))*
        (∑ u : Mask I, if ∀ j,u ∘ vars j≠f j then signBit (u i) else 0) := by
  classical
  rw [rangeEnumerator_eq_sum,rangeEnumerator_eq_sum,←Finset.sum_sub_distrib,
    Fintype.sum_prod_type,bit_sum]
  have hZero : (∑ p : Mask I×Mask J, (x^(weight (codeword w vars f i false (0,p))) -
      x^(weight (codeword w vars f i true (0,p))))) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    rw [codeword_weight,codeword_weight]
    simp only [Bool.false_eq_true,ite_false,ite_true,sub_self]
  rw [hZero,zero_add,Fintype.sum_prod_type]
  have H := all_clause_filters w hw f (fun u j => u ∘ vars j) (fun u => u i) x
    (1+Fintype.card I+Fintype.card J)
  rw [←H]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro y _
  rw [codeword_weight,codeword_weight,base_weight_ones]
  let r := 1+Fintype.card I+Fintype.card J
  let c := ∑ j : J,weight (clauseEval (f j) (u ∘ vars j) 1 (y j))
  let s := u i+∑ j : J,y j
  change x^(r+c+(s+0).val)-x^(r+c+(s+1).val) =
    x^(r+c)*(x^s.val-x^(s+1).val)
  rw [add_zero,pow_add x (r+c),pow_add x (r+c),mul_sub]

#print axioms enum_difference
end
end KiwiLean.Wave41_8
