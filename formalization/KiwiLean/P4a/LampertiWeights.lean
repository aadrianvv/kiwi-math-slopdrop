import KiwiLean.P4a.SignedBinomial

/-! Fast-mode weights and the weighted cancellation needed for
the two-filter realization. Indices start at zero for j = n + 2. -/
namespace KiwiLean.P4a
open Finset Real
noncomputable section

/-- This is minus the manuscript's signed tail coefficient. -/
def tail (H : ℝ) (n : ℕ) := signed (2*H) (n+2) / 2

def rate (H : ℝ) (n : ℕ) := ((n:ℝ)+2) - H

def balance (H : ℝ) := H/2 + H*(1-H)

variable {H p : ℝ}

theorem rate_gt_one (h : H < 1) (n : ℕ) : 1 < rate H n := by
  unfold rate
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem balance_pos (h₀ : 0 < H) (h₁ : H < 1) : 0 < balance H :=
  add_pos (by positivity) (mul_pos h₀ (sub_pos.mpr h₁))

private theorem signed_factor (hp : p < 2) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ signed p (n+2) = c*(p*(p-1)) := by
  induction n with
  | zero =>
    have hh := signed_rec p 1
    rw [signed_one,Nat.cast_one] at hh
    exact ⟨1/2, by norm_num, by change signed p 2 = _; linarith only [hh]⟩
  | succ n ih =>
    obtain ⟨c,hc,he⟩ := ih
    have hu : 0 < (n:ℝ)+2-p := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨((n:ℝ)+2-p)*c / (n+2+1),by positivity,?_⟩
    have hh := signed_rec p (n+2)
    rw [he] at hh
    push_cast at hh
    rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
    change signed p (n+2+1) * _ = _
    linarith only [hh]

theorem tail_pos (h₀ : 1/2 < H) (h₁ : H < 1) (n : ℕ) : 0 < tail H n := by
  obtain ⟨c,hc,he⟩ := signed_factor (p := 2*H) (by linarith) n
  rw [tail,he]
  have hp : 0 < 2*H := by linarith
  have hp' : 0 < 2*H-1 := by linarith
  positivity

theorem tail_neg (h₀ : 0 < H) (h₁ : H < 1/2) (n : ℕ) : tail H n < 0 := by
  obtain ⟨c,hc,he⟩ := signed_factor (p := 2*H) (by linarith) n
  rw [tail,he]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc
    (mul_neg_of_pos_of_neg (by positivity) (by linarith))) (by norm_num)

theorem tail_half (n : ℕ) : tail (1/2) n = 0 := by
  obtain ⟨c,_,he⟩ := signed_factor (p := 2*(1/2)) (by norm_num) n
  rw [tail,he]
  ring

theorem tail_sum (h₀ : 0 < H) (h₁ : H < 1) : HasSum (tail H) (H-1/2) := by
  have hh := (hasSum_nat_add_iff' 2).mpr
    (signed_total (p := 2*H) (by positivity) (by linarith))
  have hu := hh.div_const (2:ℝ)
  rw [sum_range_succ _ 1,sum_range_one,signed_zero,signed_one] at hu
  rw [show H-1/2 = (0-(1 + -(2*H)))/2 by ring]
  exact hu

theorem index_tail_sum (h₀ : 1/2 < H) (h₁ : H < 1) :
    HasSum (fun n : ℕ ↦ ((n:ℝ)+2) * tail H n) H := by
  have hh := (hasSum_nat_add_iff' 1).mpr
    (signed_total (p := 2*H-1) (by linarith) (by linarith))
  convert hh.mul_left (-H) using 1
  · funext n
    have he := signed_shift (2*H) (n+1)
    push_cast at he
    unfold tail
    linarith only [he]
  · simp

theorem weighted_tail_sum (h₀ : 1/2 < H) (h₁ : H < 1) :
    HasSum (fun n ↦ rate H n * tail H n) (balance H) := by
  have hm := index_tail_sum h₀ h₁
  have hs := tail_sum (show 0 < H by linarith) h₁
  convert hm.sub (hs.mul_left H) using 1
  · funext n
    unfold rate
    ring
  · unfold balance
    ring

#print axioms tail_pos
#print axioms tail_neg
#print axioms tail_sum
#print axioms weighted_tail_sum
end
end KiwiLean.P4a
