module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerF0DiagonalH

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators Polynomial Classical
variable {R : Type*} [CommRing R]

def pivotFactor (u v : R) (b : Bool) : R := if b then 1+u else 1+v

theorem pivotWeighted_cut (u v a l r e : R) (b c : Bool)
    (he : a = l+r-e)
    (hl : b && c = true → l=0) (hr : b || c = false → r=0)
    (hf : b=c → e=0) :
    pivotFactor u v b * pivotFactor u v c * a =
      (1+v)*(pivotFactor u v (b || c)*l) +
      (1+u)*(pivotFactor u v (b && c)*r) -
      (1+v)*(1+u)*e := by
  cases b <;> cases c <;>
    simp_all [pivotFactor] <;> ring

theorem sum_pivotWeighted_cut {I : Type*} [Fintype I] (u v : R)
    (a l r e w : I → R) (b c : I → Bool)
    (he : ∀ i, a i = l i+r i-e i)
    (hl : ∀ i, b i && c i = true → l i=0)
    (hr : ∀ i, b i || c i = false → r i=0)
    (hf : ∀ i, b i=c i → e i=0) :
    (∑ i, w i * (pivotFactor u v (b i)*pivotFactor u v (c i)*a i)) =
      (1+v)*(∑ i, w i * (pivotFactor u v (b i || c i)*l i)) +
      (1+u)*(∑ i, w i * (pivotFactor u v (b i && c i)*r i)) -
      (1+v)*(1+u)*(∑ i, w i * e i) := by
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pivotWeighted_cut u v _ _ _ _ _ _ (he i) (hl i) (hr i) (hf i)]
  ring

#print axioms sum_pivotWeighted_cut
end KiwiLean.Speyer.Structure
