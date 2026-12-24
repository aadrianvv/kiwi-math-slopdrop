import DirectionalAxisTail
import Mathlib.Algebra.BigOperators.Intervals

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem floor_sum_backward (p : ℕ) (hp : 0<p) (a : ℤ) :
    (∑ j∈Finset.range p,(a-(j:ℤ))/(p:ℤ))=a-(p:ℤ)+1 := by
  rw [←Finset.sum_range_reflect]
  have H (j : ℕ) (hj : j∈Finset.range p) :
      a-((p-1-j:ℕ):ℤ)=a-(p:ℤ)+1+(j:ℤ) := by
    have H := Finset.mem_range.mp hj
    rw [Nat.cast_sub (by omega : j≤p-1),Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
    ring
  calc
    _ = ∑ j∈Finset.range p,(a-(p:ℤ)+1+(j:ℤ))/(p:ℤ) :=
      Finset.sum_congr rfl (fun j hj => by rw [H j hj])
    _ = _ := sum_full_period_floors p hp _

theorem directionPacket_total_zero {σ : Type*} (P : MvPolynomial σ ℤ)
    (u : σ→₀ℕ) (r : σ) (hP : directionProjectionRing u r P=0) :
    ∑ a∈P.support,P.coeff a=0 := by
  simpa only [mul_one] using zero_projection_weighted_moment u r P hP (fun _ => 1)

theorem axis_direction_tail_mean_zero {σ : Type*} [Fintype σ]
    (u : σ→₀ℕ) (r : σ) (hr : 0<u r) (m : ℕ) (hm : 0<m)
    (P : MvPolynomial σ ℤ) (hP : directionProjectionRing u r P=0) (t : ℕ)
    (hte : ∀ a∈P.support,a r≤t) :
    ∑ j∈Finset.range (m*u r),directionalOrthantTail m u P (orthantAxis r (t+j))=0 := by
  let p := m*u r
  have hp : 0<p := Nat.mul_pos hm hr
  let F (a : σ→₀ℕ) (j : ℕ) : ℚ := (P.coeff a:ℚ)*
    ((a r:ℚ)/(p:ℚ) + ((-(((a r:ℤ)-(t:ℤ)-(j:ℤ))/(p:ℤ)):ℤ):ℚ))
  have HE (j : ℕ) :
      directionalOrthantTail m u P (orthantAxis r (t+j)) = -∑ a∈P.support,F a j := by
    rw [axis_direction_tail_formula u r hr m hm P hP _ (fun a ha => (hte a ha).trans (Nat.le_add_right _ _))]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    simp only [F,p,Nat.cast_add,sub_add_eq_sub_sub]
  rw [Finset.sum_congr rfl (fun j _ => HE j),Finset.sum_neg_distrib,Finset.sum_comm]
  suffices H : (∑ a∈P.support,∑ j∈Finset.range p,F a j) = 0 by simpa [p] using H
  have HU (a : σ→₀ℕ) :
      ∑ j∈Finset.range p,F a j = (P.coeff a:ℚ)*((t:ℚ)+(p:ℚ)-1) := by
    unfold F
    rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    simp_rw [Int.cast_neg,Finset.sum_neg_distrib,←Int.cast_sum]
    rw [floor_sum_backward p hp ((a r:ℤ)-(t:ℤ))]
    push_cast
    have H : (p:ℚ)≠0 := by exact_mod_cast hp.ne'
    field_simp [H]
    ring
  simp_rw [HU,←Finset.sum_mul,←Int.cast_sum,directionPacket_total_zero P u r hP,Int.cast_zero,zero_mul]

theorem axis_direction_tail_periodic {σ : Type*} [Fintype σ]
    (u : σ→₀ℕ) (r : σ) (hr : 0<u r) (m : ℕ) (hm : 0<m)
    (P : MvPolynomial σ ℤ) (hP : directionProjectionRing u r P=0) (t : ℕ)
    (hte : ∀ a∈P.support,a r≤t) :
    directionalOrthantTail m u P (orthantAxis r (t+m*u r)) =
      directionalOrthantTail m u P (orthantAxis r t) := by
  let p := m*u r
  have hp : (p:ℤ)≠0 := by exact_mod_cast (Nat.mul_pos hm hr).ne'
  let H (a : σ→₀ℕ) (s : ℕ) : ℚ :=
    (a r:ℚ)/(p:ℚ) + ((-(((a r:ℤ)-(s:ℤ))/(p:ℤ)):ℤ):ℚ)
  rw [axis_direction_tail_formula u r hr m hm P hP _ (fun a ha => (hte a ha).trans (Nat.le_add_right _ _)),
    axis_direction_tail_formula u r hr m hm P hP _ hte]
  change -(∑ a∈P.support,(P.coeff a:ℚ)*H a (t+p))= -(∑ a∈P.support,(P.coeff a:ℚ)*H a t)
  have he (a : σ→₀ℕ) : H a (t+p)=H a t+1 := by
    unfold H
    rw [Nat.cast_add,show (a r:ℤ)-((t:ℤ)+(p:ℤ))=((a r:ℤ)-(t:ℤ))+(p:ℤ)*(-1:ℤ) by ring,
      floor_affine_on_residue _ _ _ hp]
    push_cast
    ring
  simp_rw [he,mul_add,mul_one,Finset.sum_add_distrib,←Int.cast_sum,
    directionPacket_total_zero P u r hP,Int.cast_zero,add_zero]

#print axioms axis_direction_tail_mean_zero
#print axioms axis_direction_tail_periodic
end KiwiLean.P3a
