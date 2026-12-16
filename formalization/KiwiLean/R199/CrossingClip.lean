import KiwiLean.R199.CrossingTransport

/-!
# R199: clipping the pair integral

The positive part of 1-s-t is at most the sum of the two deficits
below 1/2. If one input lies below 1-a and the other above a then
a further a-1/2 is saved. This gives a linear bonus for the low tail.
-/

namespace KiwiLean.R199.Crossing

open Finset Real
noncomputable section

def pairAverage (P : Finset ℕ) (y : ℝ) :=
  1 - 2*mass P + (∑ p ∈ P, atom p * coord y p) +
    (∑ p ∈ P, atom p * ∑ q ∈ P, atom q * max (1-coord y p-coord y q) 0)/2

private def small (s : ℝ) : ℝ := if s ≤ 1-a then 1 else 0
private def large (s : ℝ) : ℝ := if s ≤ a then 0 else 1
private def cut (s : ℝ) := max (1/2) s - s

private theorem clip (s t : ℝ) :
    max (1-s-t) 0 ≤ cut s + cut t -
      small s * large t * (a-1/2) - large s * small t * (a-1/2) := by
  have ds := le_max_left (1/2) s
  have dt := le_max_left (1/2) t
  have us := le_max_right (1/2) s
  have ut := le_max_right (1/2) t
  unfold cut small large
  split_ifs <;> apply max_le <;> linarith [clip_a_half]

private theorem clip_sum (P : Finset ℕ) (y : ℝ) :
    (∑ p ∈ P, atom p * ∑ q ∈ P, atom q * max (1-coord y p-coord y q) 0)/2 ≤
      (∑ p ∈ P, atom p) * (∑ p ∈ P, atom p * cut (coord y p)) -
      (∑ p ∈ P, atom p * small (coord y p)) * (∑ p ∈ P, atom p * large (coord y p)) * (a-1/2) := by
  let s := coord y
  have h (p : ℕ) :
      ∑ q ∈ P, atom q * max (1-s p-s q) 0 ≤
        cut (s p) * (∑ q ∈ P, atom q) + (∑ q ∈ P, atom q * cut (s q)) -
        small (s p) * ((∑ q ∈ P, atom q * large (s q)) * (a-1/2)) -
        large (s p) * ((∑ q ∈ P, atom q * small (s q)) * (a-1/2)) := by
    simp only [sum_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_le_sum fun q _ => ?_
    exact (mul_le_mul_of_nonneg_left (clip (s p) (s q)) (atom_nonneg q)).trans_eq (by ring)
  have he := sum_le_sum (s := P) (fun p _ => mul_le_mul_of_nonneg_left (h p) (atom_nonneg p))
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← mul_assoc,← sum_mul] at he
  change (∑ p ∈ P, atom p * ∑ q ∈ P, atom q * max (1-s p-s q) 0)/2 ≤
    (∑ p ∈ P, atom p) * (∑ p ∈ P, atom p * cut (s p)) -
    (∑ p ∈ P, atom p * small (s p)) * (∑ p ∈ P, atom p * large (s p)) * (a-1/2)
  linarith

theorem clip_bound {y e : ℝ} (hy : 1 < y) {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime) (hm : 2*mass P ≤ 2) (hm' : |2*mass P-1| ≤ e) :
    pairAverage P y + (2*mass P-tau P y)*(a-1/2)*lam P y ≤ clipped P y + 2*e := by
  have hl : ∑ p ∈ P, atom p * small (coord y p) = lam P y := by
    rw [lam,I₁,← sum_atom,initial,sum_filter]
    refine sum_congr rfl fun p hp => ?_
    simp only [small,coord_le hy (pr p hp),mul_ite,mul_one,mul_zero]
  have hu : ∑ p ∈ P, atom p * large (coord y p) = 2*mass P - tau P y := by
    rw [tau,I₁,← sum_atom,← sum_atom,initial,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    simp only [large,coord_le hy (pr p hp),mul_ite,mul_one,mul_zero]
    split <;> simp
  have hc : ∑ p ∈ P, atom p * cut (coord y p) =
      clipped P y - ∑ p ∈ P, atom p * coord y p := by
    simp only [cut,mul_sub,sum_sub_distrib,clipped]
  have nn : 0 ≤ ∑ p ∈ P, atom p * cut (coord y p) :=
    sum_nonneg fun p _ => mul_nonneg (atom_nonneg p) (sub_nonneg.mpr (le_max_right _ _))
  have up : ∑ p ∈ P, atom p * cut (coord y p) ≤ 1 := by
    calc
      _ ≤ ∑ p ∈ P, atom p * (1/2) := sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (max_le
          (by linarith [coord_nonneg hy (pr p hp)]) (by linarith))) (atom_nonneg p)
      _ ≤ 1 := by rw [← sum_mul,sum_atom]; linarith
  have hi := mul_le_mul_of_nonneg_right (abs_le.mp hm').2 nn
  have lo := mul_le_mul_of_nonneg_left up ((abs_nonneg _).trans hm')
  have bound := clip_sum P y
  rw [hl,hu,sum_atom] at bound
  unfold pairAverage
  linarith [(abs_le.mp hm').1]

theorem pair_bounds {y e : ℝ} (hy : 1 < y) (he : e ≤ 1/100)
    {P : Finset ℕ} (sub : P ⊆ Nat.primesLE ⌊y⌋₊) (hm : |2*mass P-1| ≤ e) :
    (tau P y ≤ 3/10 → pairAverage P y ≤ 2*(1-a)-a*(tau P y)^2/2-lam P y/12+64/log y+6*e) ∧
    (tau P y ≤ 2*log 2-1 → pairAverage P y ≤ 2*(1-a)-a*(tau P y)^2/2+64/log y+6*e) ∧
    (2*log 2-1 ≤ tau P y → pairAverage P y ≤ 1-(2*a-1)*exp (tau P y/2)+64/log y+6*e) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hm
  have hm' : 2*mass P ≤ 2 := by linarith
  have h' : 2*mass P ≤ 1 + e := by linarith
  have hz := (abs_nonneg _).trans hm
  have h := clip_bound hy (fun p hp => Nat.prime_of_mem_primesLE (sub hp)) hm' hm
  have n := mul_nonneg (mul_nonneg (sub_nonneg.mpr (tau_le P y)) (sub_nonneg.mpr clip_a_half.le))
    (lam_nonneg P y)
  refine ⟨fun ht => ?_,fun ht => ?_,fun ht => ?_⟩
  · have c := clip_small hy hz sub hm' h' (by linarith [log_two_gt_d9])
    have b : 1/12 ≤ (2*mass P-tau P y)*(a-1/2) + (a*exp (-(tau P y/2))-1/2) := by
      have g := mul_le_mul (by linarith : 69/100 ≤ 2*mass P-tau P y)
        (by linarith [a_lower] : 106/1000 ≤ a-1/2) (by norm_num) (by linarith)
      have f := mul_le_mul a_lower.le
        (by linarith [add_one_le_exp (-(tau P y/2))] : 85/100 ≤ exp (-(tau P y/2)))
        (by norm_num) (by linarith [a_lower])
      linarith
    linarith [mul_le_mul_of_nonneg_right b (lam_nonneg P y)]
  · have c := clip_small hy hz sub hm' h' ht
    have d : 1/2 ≤ a*exp (-(tau P y/2)) := by
      rw [a,← exp_add,← log_le_iff_le_exp (by norm_num),one_div,log_inv]
      linarith
    linarith [mul_nonneg (sub_nonneg.mpr d) (lam_nonneg P y)]
  · linarith [clip_large hy hz sub hm' h' ht]

end
end KiwiLean.R199.Crossing
