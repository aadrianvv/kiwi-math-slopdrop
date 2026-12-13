import KiwiLean.P5a.RecordVisits

/-! Before the history has reached width K+1, the expected number
of visits to the original level is at most 2(K+1), uniformly in time. -/
namespace KiwiLean.P5a.Replay
open Finset
open scoped Classical
noncomputable section

def Under (K : ℕ) (x : ℤ) (w : Word) : Prop :=
  ∀ i ≤ w.length, x + height true (w.take i) ≤ (K:ℤ)

def blocked (K : ℕ) (x : ℤ) (w : Word) : ℝ :=
  ∑ i ∈ range w.length, bit (x + height true (w.take i) = 0 ∧ Under K x (w.take i))

def bank (K : ℕ) (x : ℤ) : ℝ := 2*((K:ℝ)+1-max 0 (x:ℝ))

variable {K : ℕ} {x : ℤ} {w : Word}

theorem under_cons (K : ℕ) (x : ℤ) (c : Bool) (w : Word) :
    Under K x (c::w) ↔ x ≤ K ∧ Under K (x+inc true c) w := by
  constructor
  · intro h
    refine ⟨by simpa [height] using h 0 (Nat.zero_le _),?_⟩
    intro i hi
    simpa [height,add_assoc] using h (i+1) (by simpa using hi)
  · rintro ⟨hx,hw⟩ i hi
    cases i with
    | zero => simpa [height] using hx
    | succ i => simpa [height,add_assoc] using hw i (by simpa using hi)

theorem blocked_cons (K : ℕ) (x : ℤ) (c : Bool) (w : Word) :
    blocked K x (c::w) = if x ≤ K then bit (x = 0) + blocked K (x+inc true c) w else 0 := by
  rw [blocked,List.length_cons,sum_range_succ']
  have hu : Under K x [] ↔ x ≤ K := by simp [Under,height]
  split
  next hx =>
    rw [add_comm]
    simp [under_cons,hu,height,hx,add_assoc,blocked]
  next hx => simp [under_cons,hu,height,hx]

theorem bank_nonneg (h : x ≤ (K:ℤ)+1) : 0 ≤ bank K x := by
  have he : (x:ℝ) ≤ (K:ℝ)+1 := by exact_mod_cast h
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (max_le (by positivity) he))

theorem bank_step (K : ℕ) (x : ℤ) :
    bit (x = 0) + (bank K (x+inc true false) + bank K (x+inc true true))/2 = bank K x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hh : (x:ℝ) ≤ -1 := by exact_mod_cast (show x ≤ -1 by omega)
    simp only [bit_no hx.ne,bank,inc,Bool.false_eq_true,ite_false,ite_true,
      Int.cast_add,Int.cast_neg,Int.cast_one]
    rw [max_eq_left (by linarith : (x:ℝ) + -1 ≤ 0),
      max_eq_left (by linarith : (x:ℝ) + 1 ≤ 0),max_eq_left (by linarith : (x:ℝ) ≤ 0)]
    ring
  · subst x
    norm_num [bank,inc]
    ring
  · have hh : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    simp only [bit_no hx.ne',bank,inc,Bool.false_eq_true,ite_false,ite_true,
      Int.cast_add,Int.cast_neg,Int.cast_one]
    rw [max_eq_right (by linarith : (0:ℝ) ≤ (x:ℝ) + -1),
      max_eq_right (by linarith : (0:ℝ) ≤ (x:ℝ) + 1),max_eq_right (by linarith : (0:ℝ) ≤ x)]
    ring

theorem blocked_bound (n : ℕ) (h : x ≤ (K:ℤ)+1) : av n (blocked K x) ≤ bank K x := by
  induction n generalizing x with
  | zero =>
    rw [av]
    simpa [blocked] using bank_nonneg h
  | succ n ih =>
    rw [av_succ]
    by_cases hx : x ≤ K
    · simp only [blocked_cons,ite_eq_left hx,av_add,av_const]
      have h₁ := ih (x := x + inc true false) (by unfold inc; split <;> omega)
      have h₂ := ih (x := x + inc true true) (by unfold inc; split <;> omega)
      linarith only [h₁,h₂,bank_step K x]
    · simp only [blocked_cons,ite_eq_right hx,av_const,add_zero,zero_div]
      exact bank_nonneg h

theorem blocked_start (K n : ℕ) : av n (blocked K 0) ≤ 2*((K:ℝ)+1) := by
  simpa [bank] using blocked_bound (K := K) (x := 0) n (by omega)

theorem wide_of_seen (hz : height true w = 0) (h : ¬Under K 0 w) : Wide (K:ℝ) w.reverse := by
  unfold Under at h
  push Not at h
  obtain ⟨i,hi,he⟩ := h
  have hs : height true (w.take i) + height true (w.drop i) = 0 := by
    rw [← height_add,List.take_append_drop,hz]
  have hg : (K:ℝ) < -(height true (w.drop i) : ℝ) := by
    exact_mod_cast (show (K:ℤ) < -height true (w.drop i) by omega)
  refine ⟨w.length-i,by simp,?_⟩
  rw [List.take_reverse,show w.length-(w.length-i) = i by omega,height_reverse]
  exact hg.trans_le (neg_le_abs _)

#print axioms blocked_start
#print axioms wide_of_seen
end
end KiwiLean.P5a.Replay
