import RayAffineEndpoints

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem sum_full_period_floors (m : ℕ) (hm : 0<m) (a : ℤ) :
    (∑ j∈Finset.range m,(a+(j:ℤ))/(m:ℤ))=a := by
  let F (a : ℤ) := ∑ j∈Finset.range m,(a+(j:ℤ))/(m:ℤ)
  change F a=a
  have hmZ : (0:ℤ)<m := by exact_mod_cast hm
  have hstep (a : ℤ) : F (a+1)=F a+1 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    unfold F
    rw [Finset.sum_range_succ' (f:=fun j : ℕ => (a+(j:ℤ))/((d+1:ℕ):ℤ))]
    rw [Finset.sum_range_succ (f:=fun j : ℕ => (a+1+(j:ℤ))/((d+1:ℕ):ℤ))]
    have hsum : (∑ x∈Finset.range d,(a+1+(x:ℤ))/((d+1:ℕ):ℤ)) =
        ∑ x∈Finset.range d,(a+((x+1:ℕ):ℤ))/((d+1:ℕ):ℤ) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      push_cast
      ring
    rw [hsum]
    simp only [Nat.cast_zero,add_zero]
    have h : a+1+(d:ℤ)=a+((d+1:ℕ):ℤ)*1 := by push_cast; ring
    rw [h,floor_affine_on_residue _ _ _ (by omega : ((d+1:ℕ):ℤ)≠0)]
    ring
  have h0 : F 0=0 := by
    unfold F
    apply Finset.sum_eq_zero
    intro i hi
    have H := Finset.mem_range.mp hi
    rw [zero_add,Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast H)]
  induction a using Int.induction_on with
  | zero => exact h0
  | succ a ih => rw [hstep,ih]
  | pred a ih =>
    have H := hstep (-(a:ℤ)-1)
    rw [sub_add_cancel,ih] at H
    omega

/-- A signed packet of equal-step rays with total weight zero has a
constant exact block average once their starting indices are passed. -/
theorem balanced_progression_average {ι : Type*} (I : Finset ι) (m : ℕ) (hm : 0<m)
    (a c : ι→ℤ) (hc : ∑ i∈I,c i=0) (t : ℤ) :
    (∑ j∈Finset.range m, ∑ i∈I,c i*(((t+(j:ℤ)-a i)/(m:ℤ))+1)) =
      -∑ i∈I,c i*a i := by
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  have H (i : ι) : (∑ j∈Finset.range m,(t+(j:ℤ)-a i)/(m:ℤ))=t-a i := by
    convert sum_full_period_floors m hm (t-a i) using 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  simp_rw [H,Finset.card_range,mul_one]
  have H' (i : ι) : c i*(t-a i+(m:ℤ))=c i*(t+(m:ℤ))-c i*a i := by ring
  simp_rw [H',Finset.sum_sub_distrib,←Finset.sum_mul,hc,zero_mul,zero_sub]

#print axioms balanced_progression_average
end KiwiLean.P3a
