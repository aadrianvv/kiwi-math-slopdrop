module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotProjection
public import KiwiLean.SpeyerP2aFullSupport.SpeyerSumGeometry

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators
variable {A B R : Type*} [Fintype A] [Fintype B] [AddCommGroup R]

def blockZero (A R : Type*) [Fintype A] [AddCommGroup R] : AddSubgroup ((A → R) × R) where
  carrier := {u | (∑ i, u.1 i)+u.2=0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (∑ i,x.1 i)+x.2=0 at hx
    change (∑ i,y.1 i)+y.2=0 at hy
    change (∑ i,(x.1 i+y.1 i))+(x.2+y.2)=0
    rw [Finset.sum_add_distrib]
    rw [show (∑ i,x.1 i)+(∑ i,y.1 i)+(x.2+y.2) =
      ((∑ i,x.1 i)+x.2)+((∑ i,y.1 i)+y.2) by abel,hx,hy,zero_add]
  neg_mem' := by
    intro x hx
    change (∑ i,x.1 i)+x.2=0 at hx
    change (∑ i,-x.1 i)+ -x.2=0
    rw [Finset.sum_neg_distrib,←neg_add,hx,neg_zero]

def mergedZero (A B R : Type*) [Fintype A] [Fintype B] [AddCommGroup R] :
    AddSubgroup ((A → R) × (B → R) × R) where
  carrier := {u | (∑ i,u.1 i)+(∑ j,u.2.1 j)+u.2.2=0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (∑ i,x.1 i)+(∑ j,x.2.1 j)+x.2.2=0 at hx
    change (∑ i,y.1 i)+(∑ j,y.2.1 j)+y.2.2=0 at hy
    change (∑ i,(x.1 i+y.1 i))+(∑ j,(x.2.1 j+y.2.1 j))+(x.2.2+y.2.2)=0
    simp only [Finset.sum_add_distrib]
    rw [show (((∑ i,x.1 i)+(∑ i,y.1 i))+((∑ j,x.2.1 j)+(∑ j,y.2.1 j)))+(x.2.2+y.2.2) =
      ((∑ i,x.1 i)+(∑ j,x.2.1 j)+x.2.2)+((∑ i,y.1 i)+(∑ j,y.2.1 j)+y.2.2) by abel,
      hx,hy,zero_add]
  neg_mem' := by
    intro x hx
    change (∑ i,x.1 i)+(∑ j,x.2.1 j)+x.2.2=0 at hx
    change (∑ i,-x.1 i)+(∑ j,-x.2.1 j)+ -x.2.2=0
    simp only [Finset.sum_neg_distrib,←neg_add,hx,neg_zero]

def zeroPivotMerge : (blockZero A R × blockZero B R) ≃+ mergedZero A B R where
  toFun x := ⟨(x.1.val.1,x.2.val.1,x.1.val.2+x.2.val.2),by
    have a : (∑ i,x.1.val.1 i)+x.1.val.2=0 := x.1.property
    have b : (∑ i,x.2.val.1 i)+x.2.val.2=0 := x.2.property
    change (∑ i,x.1.val.1 i)+(∑ j,x.2.val.1 j)+(x.1.val.2+x.2.val.2)=0
    rw [show (∑ i,x.1.val.1 i)+(∑ j,x.2.val.1 j)+(x.1.val.2+x.2.val.2) =
      ((∑ i,x.1.val.1 i)+x.1.val.2)+((∑ j,x.2.val.1 j)+x.2.val.2) by abel,a,b,zero_add]⟩
  invFun x := (⟨(x.val.1,-∑ i,x.val.1 i),by
      change (∑ i,x.val.1 i) + -(∑ i,x.val.1 i) = 0
      exact add_neg_cancel _⟩,
    ⟨(x.val.2.1,-∑ i,x.val.2.1 i),by
      change (∑ i,x.val.2.1 i) + -(∑ i,x.val.2.1 i) = 0
      exact add_neg_cancel _⟩)
  left_inv x := by
    apply Prod.ext <;> apply Subtype.ext <;> apply Prod.ext <;> try rfl
    · exact (eq_neg_of_add_eq_zero_right x.1.property).symm
    · exact (eq_neg_of_add_eq_zero_right x.2.property).symm
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · change -(∑ i,x.val.1 i)+ -(∑ j,x.val.2.1 j)=x.val.2.2
        rw [←neg_add,eq_neg_of_add_eq_zero_right x.property]
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · change (x.1.val.2+y.1.val.2)+(x.2.val.2+y.2.val.2) =
          (x.1.val.2+x.2.val.2)+(y.1.val.2+y.2.val.2)
        abel

#print axioms zeroPivotMerge
end KiwiLean.Speyer.Structure
