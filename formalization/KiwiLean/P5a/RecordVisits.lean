import KiwiLean.P5a.RecordReturn

/-! The first b visits include the sign immediately following each
visit. Greedy matching consumes this sign, not an entire excursion. -/
namespace KiwiLean.P5a.Replay
open Finset
open scoped Classical
noncomputable section

def indices (x : ℤ) (w : Word) : Finset ℕ :=
  (range w.length).filter (fun i ↦ x + height true (w.take i) = 0)

def used (b : ℕ) (x : ℤ) (w : Word) : Finset ℕ :=
  (indices x w).filter (fun i ↦ (indices x (w.take i)).card < b)

def signAt (w : Word) (i : ℕ) : ℝ := if w[i]? = some true then 1 else -1

def score (b : ℕ) (x : ℤ) (w : Word) : ℝ := ∑ i ∈ used b x w, signAt w i

variable {b n i j : ℕ} {x : ℤ} {w : Word}

theorem mem_indices :
    i ∈ indices x w ↔ i < w.length ∧ x + height true (w.take i) = 0 := by
  simp [indices]

theorem mem_used :
    i ∈ used b x w ↔ i ∈ indices x w ∧ (indices x (w.take i)).card < b := mem_filter

theorem visits_eq (w : Word) : visits w = (indices 0 w).card := by
  have he : (range w.length).filter (zeroAt w) = indices 0 w := by
    ext i
    simp [zeroAt,indices]
  rw [visits,sum_ite,sum_const_zero,add_zero,sum_const,nsmul_one,he,Nat.cast_id]

private theorem indices_succ (x : ℤ) (c : Bool) (w : Word) (i : ℕ) :
    i+1 ∈ indices x (c::w) ↔ i ∈ indices (x+inc true c) w := by
  simp only [mem_indices,List.length_cons,Nat.succ_lt_succ_iff,List.take_succ_cons,
    height,add_assoc]

theorem indices_cons (x : ℤ) (c : Bool) (w : Word) :
    indices x (c::w) = if x = 0 then insert 0 ((indices (x+inc true c) w).image Nat.succ)
      else (indices (x+inc true c) w).image Nat.succ := by
  ext i
  cases i with
  | zero => split <;> simp [mem_indices,height, *]
  | succ i => rw [indices_succ]; split <;> simp

theorem indices_card_cons (x : ℤ) (c : Bool) (w : Word) :
    (indices x (c::w)).card = (indices (x+inc true c) w).card + if x = 0 then 1 else 0 := by
  rw [indices_cons]
  split <;> simp [card_image_of_injective _ Nat.succ_injective]

@[simp] theorem used_zero (x : ℤ) (w : Word) : used 0 x w = ∅ := by
  ext i; simp [mem_used]

theorem used_cons (b : ℕ) (x : ℤ) (c : Bool) (w : Word) :
    used (b+1) x (c::w) = if x = 0 then insert 0 ((used b (x+inc true c) w).image Nat.succ)
      else (used (b+1) (x+inc true c) w).image Nat.succ := by
  ext i
  cases i with
  | zero =>
    split <;> simp [mem_used,height,indices, *]
  | succ i =>
    rw [mem_used,indices_succ,List.take_succ_cons,indices_card_cons]
    by_cases h : x = 0 <;> simp [h,mem_used]

theorem used_card (b : ℕ) (x : ℤ) (w : Word) :
    (used b x w).card = min b (indices x w).card := by
  induction w generalizing b x with
  | nil => simp [used,indices]
  | cons c w ih =>
    cases b with
    | zero => simp
    | succ b =>
      rw [used_cons,indices_card_cons]
      have hs : ∀ S : Finset ℕ, 0 ∉ S.image Nat.succ := by simp
      split <;> simp only [card_insert_of_notMem (hs _),
        card_image_of_injective _ Nat.succ_injective,ih] <;> omega

theorem score_cons (b : ℕ) (x : ℤ) (c : Bool) (w : Word) :
    score (b+1) x (c::w) = if x = 0 then
      (inc true c : ℝ) + score b (x+inc true c) w else score (b+1) (x+inc true c) w := by
  unfold score
  rw [used_cons]
  have hs : ∀ S : Finset ℕ, 0 ∉ S.image Nat.succ := by simp
  split
  · rw [sum_insert (hs _),sum_image Nat.succ_injective.injOn]
    cases c <;> simp [signAt,inc]
  · rw [sum_image Nat.succ_injective.injOn]
    simp [signAt]

theorem score_mean (n b : ℕ) (x : ℤ) : av n (score b x) = 0 := by
  induction n generalizing b x with
  | zero => simp [av,score,used,indices]
  | succ n ih =>
    cases b with
    | zero =>
      have hz : score 0 x = fun _ ↦ 0 := by funext w; simp [score]
      rw [hz,av_const]
    | succ b =>
      rw [av_succ]
      by_cases hx : x = 0
      · simp only [score_cons,ite_eq_left hx,av_add,av_const,ih]
        norm_num [inc]
      · simp only [score_cons,ite_eq_right hx,ih]
        norm_num

private theorem score_coin (n b : ℕ) (x : ℤ) (u : ℝ) :
    av n (fun w ↦ (u + score b x w)^2) =
      u^2 + av n (fun w ↦ (score b x w)^2) := by
  simp only [add_sq,av_add,av_const,av_mul,score_mean,mul_zero,add_zero]

theorem score_variance (n b : ℕ) (x : ℤ) :
    av n (fun w ↦ (score b x w)^2) ≤ b := by
  induction n generalizing b x with
  | zero => simp [av,score,used,indices]
  | succ n ih =>
    cases b with
    | zero => simp [score,av_const]
    | succ b =>
      rw [av_succ]
      by_cases hx : x = 0
      · simp only [score_cons,ite_eq_left hx,score_coin]
        norm_num [inc]
        linarith only [ih b (x - 1),ih b (x + 1),ih b (x + -1)]
      · simp only [score_cons,ite_eq_right hx]
        linarith only [ih (b+1) (x + inc true false),ih (b+1) (x + inc true true)]

#print axioms score_variance
end
end KiwiLean.P5a.Replay
