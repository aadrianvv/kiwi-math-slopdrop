import KiwiLean.Wave36_5Metric
import KiwiLean.Wave36_5Lower

namespace KiwiLean.Wave36_5Orbit

open Finset
open KiwiLean.Wave36_5Induction KiwiLean.Wave36_5Kendall KiwiLean.Wave36_5Metric

noncomputable def orbit {n : ℕ} (p : P n) : EuclideanSpace ℝ (Fin (n+1)) :=
  WithLp.toLp 2 (fun a => (p.symm a).val)

noncomputable def normalized {n : ℕ} (p : P n) : EuclideanSpace ℝ (Fin (n+1)) :=
  (Real.sqrt 2)⁻¹ • orbit p

theorem orbit_wordSquare {n : ℕ} (p q : P n) :
    ‖orbit p-orbit q‖^2 = wordSquare (q⁻¹*p) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ a, (((p.symm a).val:ℝ)-(q.symm a).val)^2) = _
  have E := Equiv.sum_comp p (fun a => (((p.symm a).val:ℝ)-(q.symm a).val)^2)
  rw [← E]
  simp only [p.symm_apply_apply,wordSquare,Equiv.Perm.mul_apply]
  apply sum_congr rfl
  intro i _
  change (((i.val:ℝ)-(q.symm (p i)).val)^2) = (((q.symm (p i)).val:ℝ)-i.val)^2
  ring

theorem normalized_wordSquare {n : ℕ} (p q : P n) :
    ‖normalized p-normalized q‖^2 = wordSquare (q⁻¹*p)/2 := by
  unfold normalized
  rw [← smul_sub,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg 2),
    mul_pow,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),orbit_wordSquare]
  ring

theorem normalized_edge {n : ℕ} (p : P n) (i : Fin n) :
    ‖normalized (p*adjSwap i)-normalized p‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  rw [normalized_wordSquare,inv_mul_cancel_left]
  have e := wordSquare_swap (1 : P n) i
  simp only [one_mul,Equiv.Perm.one_apply,wordSquare,sub_self,zero_pow (by decide : (2:ℕ)≠0),
    sum_const_zero,Fin.val_castSucc,Fin.val_succ,Nat.cast_succ] at e
  have E : wordSquare (adjSwap i) = 2 := by
    change 0 - wordSquare (adjSwap i) = 2*((i.val:ℝ)-(i.val+1)) at e
    linarith
  norm_num [E]

#print axioms normalized_wordSquare
#print axioms normalized_edge

theorem fin_square_range (m : ℕ) :
    (∑ i ∈ range m, (i:ℝ)^2) = (m:ℝ)*((m:ℝ)-1)*(2*(m:ℝ)-1)/6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

theorem reversal_wordSquare (n : ℕ) :
    wordSquare (Fin.revPerm : P n) = ((n:ℝ)+1)*(n:ℝ)*((n:ℝ)+2)/3 := by
  unfold wordSquare
  have E (i : Fin (n+1)) :
      ((((Fin.revPerm : P n) i).val:ℝ)-(i.val:ℝ))^2 = ((n:ℝ)-2*i.val)^2 := by
    change (((Fin.rev i).val:ℝ)-(i.val:ℝ))^2 = _
    have hi : i.val ≤ n := by omega
    rw [Fin.val_rev]
    rw [show n+1-(i.val+1)=n-i.val by omega, Nat.cast_sub hi]
    ring
  simp only [E]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((n:ℝ)-2*(i:ℝ))^2)]
  calc
    _ = ∑ i ∈ range (n+1), ((n:ℝ)^2 - 4*n*(i:ℝ) + 4*(i:ℝ)^2) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,← mul_sum,
        range_cast_sum,fin_square_range,Nat.cast_succ]
      ring

theorem exact_reversal_chord (n : ℕ) (p : P n) :
    ‖normalized (p*Fin.revPerm)-normalized p‖^2 = ((n:ℝ)+1)*(n:ℝ)*((n:ℝ)+2)/6 := by
  rw [normalized_wordSquare,inv_mul_cancel_left,reversal_wordSquare]
  ring

theorem exact_reversal_distance (n : ℕ) (p : P n) :
    2*(swapGraph n).dist p (p*Fin.revPerm) = (n+1)*n := by
  have H := graph_dist_left p (1:P n) Fin.revPerm
  rw [mul_one] at H
  rw [H,SimpleGraph.dist_comm,graph_dist_to_one]
  have E := hamming_reversal (1:P n)
  rw [one_mul] at E
  exact E

#print axioms exact_reversal_chord
#print axioms exact_reversal_distance
end KiwiLean.Wave36_5Orbit
