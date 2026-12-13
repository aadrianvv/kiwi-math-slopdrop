import KiwiLean.P5a.RecordBarrier
import Mathlib.Tactic.GCongr

/-! Deterministic all-scale extreme counts for reversed histories.
The widths d and e are real; no discretization or ceiling loss is needed. -/
namespace KiwiLean.P5a.Replay
open Finset
open scoped Classical
noncomputable section

def inc (o b : Bool) : ℤ := if b = o then 1 else -1

def height (o : Bool) : Word → ℤ
  | [] => 0
  | b :: w => inc o b + height o w

def draw (o : Bool) : ℕ → Word → ℕ
  | y, [] => y
  | y, b :: w => draw o (step o b y) w

theorem height_add (o : Bool) (p t : Word) :
    height o (p ++ t) = height o p + height o t := by
  induction p with
  | nil => simp [height]
  | cons b p ih => simp only [List.cons_append,height,ih,add_assoc]

theorem height_reverse (o : Bool) (p : Word) : height o p.reverse = height o p := by
  induction p with
  | nil => rfl
  | cons b p ih => simp only [List.reverse_cons,height_add,ih,height,zero_add,add_comm]

theorem height_flip (p : Word) : height false p = -height true p := by
  induction p with
  | nil => simp [height]
  | cons b p ih => cases b <;> simp [height,inc,ih] <;> omega

theorem height_step (o b : Bool) (y : ℕ) :
    (step o b y : ℤ) - charge o b y = (y:ℤ) + inc o b := by
  by_cases hb : b = o
  · simp [hb,step,charge,inc]
  by_cases hy : y = 0 <;> simp [step,charge,inc,hb,hy]
  omega

theorem draw_eq (o : Bool) (y : ℕ) (p : Word) :
    (draw o y p : ℤ) = y + height o p + bottom o y p := by
  induction p generalizing y with
  | nil => simp [draw,height,bottom]
  | cons b p ih =>
    rw [draw,ih,height,bottom,Nat.cast_add]
    linarith only [height_step o b y]

private theorem at_bottom (o : Bool) (y : ℕ) (p : Word) :
    bottom o y p = 0 ∨ ∃ i ≤ p.length,
      (y:ℤ) + height o (p.take i) = -(bottom o y p : ℤ) := by
  induction p generalizing y with
  | nil => exact .inl rfl
  | cons b p ih =>
    have lift (i : ℕ) (hi : i ≤ p.length)
        (he : (step o b y : ℤ) + height o (p.take i) = -(bottom o (step o b y) p : ℤ)) :
        ∃ j ≤ (b :: p).length,
          (y:ℤ) + height o ((b :: p).take j) = -(bottom o y (b :: p) : ℤ) := by
      refine ⟨i+1,by simpa using hi,?_⟩
      rw [List.take_succ_cons,height,bottom,Nat.cast_add]
      linarith only [height_step o b y,he]
    rcases ih (step o b y) with h | ⟨i,hi,he⟩
    · by_cases hc : charge o b y = 0
      · exact .inl (by rw [bottom,h,hc])
      have h' : step o b y = 0 := by
        unfold charge at hc
        split at hc
        next hb => simp [step,hb.1,hb.2]
        · contradiction
      exact .inr (lift 0 (Nat.zero_le _) (by rw [h]; simp [h',height]))
    · exact .inr (lift i hi he)

theorem min_height (o : Bool) (w : Word) (j : ℕ) :
    ∃ i ≤ j, height o (w.take i) = -(bottom o 0 (w.take j) : ℤ) := by
  rcases at_bottom o 0 (w.take j) with hh | ⟨i,hi,he⟩
  · exact ⟨0,Nat.zero_le _,by simp [hh,height]⟩
  have hij : i ≤ j := by rw [List.length_take] at hi; omega
  rw [List.take_take,min_eq_left hij] at he
  exact ⟨i,hij,by simpa using he⟩

theorem bill_prefix (o : Bool) (y j : ℕ) (w : Word) (h : j ≤ w.length) :
    bill o y (w.take j) = ∑ i ∈ range j, fee (draw o y (w.take i)) := by
  induction j generalizing y w with
  | zero => simp [bill]
  | succ j ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      rw [List.take_succ_cons,bill,ih _ _ (by simpa using h),sum_range_succ']
      simp only [List.take_succ_cons,draw,List.take_zero,add_comm]

def Low (o : Bool) (w : Word) (e : ℝ) (i : ℕ) : Prop :=
  ∀ r ≤ i, (height o (w.take i) : ℝ) - height o (w.take r) ≤ e

def Wide (K : ℝ) (p : Word) : Prop :=
  ∃ i ≤ p.length, K < |(height true (p.take i) : ℝ)|

def Confined (w : Word) (d : ℝ) (i : ℕ) : Prop :=
  ∀ r ≤ i, |(height true (w.take r) : ℝ)| ≤ d

variable {o : Bool} {w : Word} {A K d e : ℝ} {S : Finset ℕ}

theorem fee_pays {i : ℕ} (h : Low o w e i) :
    1 ≤ (8*(1+e)^2)*fee (draw o 0 (w.take i)) := by
  obtain ⟨r,hr,he⟩ := min_height o w i
  have hx : (draw o 0 (w.take i) : ℝ) ≤ e := by
    have hg : (draw o 0 (w.take i) : ℤ) = height o (w.take i) - height o (w.take r) := by
      rw [draw_eq,he]; simp
    rw [← Int.cast_natCast, hg, Int.cast_sub]
    exact h r hr
  rw [fee,← mul_div_assoc,mul_one]
  refine (one_le_div (by positivity)).mpr ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [hx]) 2) (by norm_num)

theorem count_safe (h : Safe A w) (ha : 0 ≤ A) (hd : 0 ≤ d)
    (hlen : ∀ i ∈ S, i ≤ w.length) (hc : ∀ i ∈ S, Confined w d i)
    (hl : ∀ i ∈ S, Low o w e i) :
    (S.card:ℝ) ≤ 1 + 8*(A+2*d)*(1+e)^2 := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst S; simp only [card_empty,Nat.cast_zero]; positivity
  let j := S.max' hS
  have hj : j ∈ S := S.max'_mem _
  have hs : S.erase j ⊆ range j := by
    intro i hi
    obtain ⟨hi',hi⟩ := mem_erase.mp hi
    exact mem_range.mpr (lt_of_le_of_ne (le_max' _ _ hi) hi')
  obtain ⟨r,hr,he⟩ := min_height o w j
  have hd' : (bottom o 0 (w.take j) : ℝ) ≤ d := by
    have hh := hc j hj r hr
    have hh' : |(height o (w.take r) : ℝ)| ≤ d := by
      cases o
      · simpa only [height_flip,Int.cast_neg,abs_neg] using hh
      · exact hh
    simpa [he] using hh'
  have hb := h o (w.take j) (w.drop j) (List.take_append_drop _ _)
  rw [bill_prefix o 0 j w (hlen j hj)] at hb
  have hsum : ((S.erase j).card:ℝ) ≤ (8*(1+e)^2)*(A+2*d) := by
    calc
      _ = ∑ _i ∈ S.erase j, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ S.erase j, (8*(1+e)^2)*fee (draw o 0 (w.take i)) :=
        sum_le_sum fun i hi ↦ fee_pays (hl i (mem_of_mem_erase hi))
      _ ≤ ∑ i ∈ range j, (8*(1+e)^2)*fee (draw o 0 (w.take i)) :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by unfold fee; positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (by linarith only [hb,hd']) (by positivity)
  have heq : ((S.erase j).card:ℝ) + 1 = S.card := by
    exact_mod_cast card_erase_add_one hj
  linarith only [heq,hsum]

theorem count_all_scales {p u : Word} (h : Safe K (p ++ u)) (hp : Safe A p)
    (hw : Wide K p) (ha : 0 ≤ A) (hk : 0 ≤ K) (hd : 0 ≤ d)
    (hlen : ∀ i ∈ S, i ≤ (p ++ u).length) (hc : ∀ i ∈ S, Confined (p ++ u) d i)
    (hl : ∀ i ∈ S, Low o (p ++ u) e i) :
    (S.card:ℝ) ≤ 1 + 8*(A+3*d)*(1+e)^2 := by
  rcases le_or_gt K d with hkd | hkd
  · refine (count_safe h hk hd hlen hc hl).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (sq_nonneg _))
  obtain ⟨j,hj,hj'⟩ := hw
  have hlen' (i : ℕ) (hi : i ∈ S) : i ≤ p.length := by
    by_contra! hpi
    have he := hc i hi j (hj.trans hpi.le)
    rw [List.take_append_of_le_length hj] at he
    linarith
  have hc' (i : ℕ) (hi : i ∈ S) : Confined p d i := by
    intro r hr
    simpa only [List.take_append_of_le_length (hr.trans (hlen' i hi))] using hc i hi r hr
  have hl' (i : ℕ) (hi : i ∈ S) : Low o p e i := by
    intro r hr
    simpa only [List.take_append_of_le_length (hlen' i hi),
      List.take_append_of_le_length (hr.trans (hlen' i hi))] using hl i hi r hr
  refine (count_safe hp ha hd hlen' hc' hl').trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (sq_nonneg _))

#print axioms count_all_scales
end
end KiwiLean.P5a.Replay
