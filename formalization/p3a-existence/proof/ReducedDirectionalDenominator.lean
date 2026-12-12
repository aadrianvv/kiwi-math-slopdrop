import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

namespace KiwiLean.P3a
open scoped BigOperators Classical

section
variable {ι A : Type*} [DecidableEq ι] [CommRing A] [IsDomain A] [DecompositionMonoid A]

omit [IsDomain A] in
theorem reduced_direction_denominators_dvd {I : Finset ι}
    (W P E₀ : A) (N D : ι→A)
    (hco : ∀ i∈I,∀ j∈I,i≠j → IsRelPrime (D i) (D j))
    (hred : ∀ i∈I,IsRelPrime (D i) (N i))
    (h : W*(E₀*(∏ k∈I,D k)+(∑ j∈I,N j*(∏ k∈I.erase j,D k)))=P*(∏ k∈I,D k)) :
    (∏ k∈I,D k)∣W := by
  classical
  apply Finset.prod_dvd_of_isRelPrime (fun i hi j hj hij => hco i hi j hj hij)
  intro i hi
  let T := ∏ k∈I,D k
  let E := ∑ j∈I.erase i,N j*(∏ k∈I.erase j,D k)
  let A₀ := N i*(∏ k∈I.erase i,D k)
  have hTi : D i∣T := Finset.dvd_prod_of_mem D hi
  have hEi : D i∣E := by
    apply Finset.dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem D
      (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm,hi⟩)) _
  have he : W*(E₀*T+E+A₀)=P*T := by
    rw [add_assoc,show E+A₀=∑ j∈I,N j*(∏ k∈I.erase j,D k) from
      Finset.sum_erase_add _ _ hi]
    exact h
  have hA₀ : D i∣W*A₀ := by
    have H := dvd_sub (dvd_mul_of_dvd_right hTi P)
      (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hTi E₀) hEi) W)
    rwa [←he,mul_add,add_sub_cancel_left] at H
  apply IsRelPrime.dvd_of_dvd_mul_right _ hA₀
  apply (hred i hi).mul_right
  exact IsRelPrime.prod_right (fun k hk =>
    hco i hi k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm)

theorem weight_eval_is_product_reduced_direction_denominators
    (I : Finset ι) (W P E₀ : A) (N D : ι→A)
    (F : A→+*ℤ) (hW : 0<F W) (hP : F P = -1)
    (hD : ∀ i∈I,0<F (D i))
    (hco : ∀ i∈I,∀ j∈I,i≠j → IsRelPrime (D i) (D j))
    (hred : ∀ i∈I,IsRelPrime (D i) (N i))
    (h : W*(E₀*(∏ k∈I,D k)+(∑ j∈I,N j*(∏ k∈I.erase j,D k)))=P*(∏ k∈I,D k)) :
    F W=∏ k∈I,F (D k) := by
  classical
  obtain ⟨Q,hQ⟩ := reduced_direction_denominators_dvd W P E₀ N D hco hred h
  let V := ∏ k∈I,F (D k)
  have hV : 0<V := Finset.prod_pos hD
  rw [hQ,mul_assoc] at h
  have hNZ : (∏ k∈I,D k)≠0 := by
    intro hz
    have he := congrArg F hz
    rw [map_prod,map_zero] at he
    exact hV.ne' he
  have hF := congrArg F (mul_left_cancel₀ hNZ (h.trans (mul_comm _ _)))
  rw [map_mul,hP] at hF
  have hU : IsUnit (F Q) := isUnit_of_dvd_one ⟨-(F _),(show F Q * (-(F _))=1 by
    rw [mul_neg,hF]; decide).symm⟩
  have hQP : 0<F Q := by
    rw [hQ,map_mul,map_prod] at hW
    exact pos_of_mul_pos_right hW hV.le
  have hQ1 : F Q=1 := (Int.isUnit_iff.mp hU).resolve_right (by omega)
  rw [hQ,map_mul,map_prod,hQ1,mul_one]

#print axioms weight_eval_is_product_reduced_direction_denominators
end
end KiwiLean.P3a
