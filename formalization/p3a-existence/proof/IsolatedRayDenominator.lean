import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace KiwiLean.P3a
open scoped BigOperators Classical

/-- Under an exact polynomial denominator identity, a projection killing just
one directional denominator also kills that group's numerator. -/
theorem directional_numerator_vanishes {ι A B : Type*} [CommRing A] [CommRing B]
    [IsDomain B] [DecidableEq ι] (I : Finset ι) (i : ι) (hi : i∈I)
    (F : A→+*B) (W P : A) (N D : ι→A)
    (hW : F W≠0) (hDi : F (D i)=0) (hD : ∀ j∈I,j≠i → F (D j)≠0)
    (he : W*(∑ j∈I,N j*(∏ k∈I.erase j,D k))=P*(∏ k∈I,D k)) :
    F (N i)=0 := by
  classical
  have H := congrArg F he
  simp only [map_mul,map_sum,map_prod] at H
  have hs : (∑ j∈I,F (N j)*(∏ k∈I.erase j,F (D k))) =
      F (N i)*(∏ k∈I.erase i,F (D k)) := by
    refine Finset.sum_eq_single_of_mem i hi ?_
    intro j _ hj
    have HZ := Finset.prod_eq_zero (f:=fun k => F (D k)) (Finset.mem_erase.mpr ⟨Ne.symm hj,hi⟩) hDi
    rw [HZ,mul_zero]
  have h0 := Finset.prod_eq_zero (f:=fun k => F (D k)) hi hDi
  rw [hs,h0,mul_zero] at H
  have hp : (∏ k∈I.erase i,F (D k))≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun k hk => hD k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk))
  exact (mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hW)).resolve_right hp

#print axioms directional_numerator_vanishes
end KiwiLean.P3a
