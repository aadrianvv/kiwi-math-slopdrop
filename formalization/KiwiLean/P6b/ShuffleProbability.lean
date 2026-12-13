import KiwiLean.P6b.ShuffleSecond

/-! First and second probabilities for a mask and its sample mean. -/
namespace KiwiLean.P6b.TwoPart
open Finset
noncomputable section

private theorem choose2_twice (n : ℕ) :
    2*n.choose 2 = n*(n-1) := by
  rcases n with _|n
  · simp
  rcases n with _|n
  · simp
  rw [Nat.choose_two_right]
  have h : 2 ∣ (n+2)*(n+1) := by
    rcases Nat.even_or_odd n with h|h
    · obtain ⟨d,hd⟩ := h
      rw [hd]
      use (d+1)*(d+d+1)
      ring
    · obtain ⟨d,hd⟩ := h
      rw [hd]
      use (d+d+3)*(d+1)
      ring
  simpa only [Nat.succ_sub_one] using Nat.mul_div_cancel' h

theorem single_probability {n j : ℕ} (hj : 0 < j) (hn : j ≤ n) :
    ((n-1).choose (j-1):ℝ)/(n.choose j:ℝ) = (j:ℝ)/n := by
  have H := Nat.choose_mul (n := n) (k := j) (s := 1) (Nat.succ_le_of_lt hj)
  simp only [Nat.choose_one_right] at H
  have HR : (n.choose j:ℝ)*j = (n:ℝ)*(n-1).choose (j-1) := by exact_mod_cast H
  have hc : (0:ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hn
  have hp : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le hj hn
  rw [div_eq_div_iff hc.ne' hp.ne']
  linarith only [HR, mul_comm ((n-1).choose (j-1):ℝ) n, mul_comm (j:ℝ) (n.choose j:ℝ)]

theorem pair_probability {n j : ℕ} (hj : 2 ≤ j) (hn : j ≤ n) :
    ((n-2).choose (j-2):ℝ)/(n.choose j:ℝ) = ((j:ℝ)*((j:ℝ)-1))/((n:ℝ)*((n:ℝ)-1)) := by
  have H := Nat.choose_mul (n := n) (k := j) (s := 2) hj
  have H' := congrArg (2*·) H
  rw [show 2*(n.choose j*j.choose 2) = n.choose j*(2*j.choose 2) by ring,
      show 2*(n.choose 2*(n-2).choose (j-2)) = (2*n.choose 2)*(n-2).choose (j-2) by ring,
      choose2_twice,choose2_twice] at H'
  have HR : (n.choose j:ℝ)*(j*((j:ℝ)-1)) = (n*((n:ℝ)-1))*((n-2).choose (j-2):ℝ) := by
    have H'' := congrArg (fun q : ℕ ↦ (q:ℝ)) H'
    simpa only [Nat.cast_mul,Nat.cast_sub (show 1 ≤ j by omega),
      Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one] using H''
  have hc : (0:ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hn
  have hp : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  rw [div_eq_div_iff hc.ne' (by positivity)]
  linear_combination -HR

end
end KiwiLean.P6b.TwoPart
