import KiwiLean.P5a.RecordWords
import Mathlib.Tactic.Push

/-! A single inverse-square potential controls all backward-extreme
counts. There is no union bound over spatial scales. -/
namespace KiwiLean.P5a.Replay
open Real
open scoped Classical
noncomputable section

def fee (y : ℕ) : ℝ := 1/(8*((y:ℝ)+1)^2)
def cap (y : ℕ) : ℝ := √((y:ℝ)+1)

private theorem sqrt_curve {x : ℝ} (h : 1 ≤ x) :
    (√(x-1) + √(x+1))/2 ≤ √x * (1-1/(8*x^2)) := by
  have hx : 0 < x := by linarith
  have hu := sq_sqrt (by linarith : 0 ≤ x-1)
  have hv := sq_sqrt (by linarith : 0 ≤ x+1)
  have hq : (√(x-1) * √(x+1))^2 = x^2-1 := by rw [mul_pow,hu,hv]; ring
  have he : x * (√(x-1) * √(x+1)) ≤ x^2-1/2 := by
    nlinarith only [hq,sq_nonneg (x-√(x-1) * √(x+1))]
  have hlow : 0 ≤ 1 - 1/(8*x^2) := sub_nonneg.mpr
    (div_le_one_of_le₀ (by nlinarith) (by positivity))
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) hlow)
  rw [mul_pow,sq_sqrt hx.le]
  apply le_of_mul_le_mul_left _ hx
  calc
    x * ((√(x-1) + √(x+1))/2)^2
      = (x^2 + x*(√(x-1)*√(x+1)))/2 := by
        rw [div_pow,add_sq,hu,hv]
        ring
    _ ≤ (x^2+(x^2-1/2))/2 := by linarith only [he]
    _ = x*(x*(1-2*(1/(8*x^2)))) := by field_simp; ring
    _ ≤ x*(x*(1-1/(8*x^2))^2) := by
      apply mul_le_mul_of_nonneg_left _ hx.le
      apply mul_le_mul_of_nonneg_left _ hx.le
      nlinarith only [sq_nonneg (1/(8*x^2))]

def step (o b : Bool) (y : ℕ) := if b = o then y+1 else y-1
def charge (o b : Bool) (y : ℕ) : ℕ := if b ≠ o ∧ y = 0 then 1 else 0

def coin (o b : Bool) (y : ℕ) : ℝ := fee y - 2*charge o b y

theorem capital_step (y : ℕ) (o : Bool) (a : ℝ) :
    (exp (a + coin o false y) * cap (step o false y) +
     exp (a + coin o true y) * cap (step o true y))/2 ≤ exp a * cap y := by
  have ht : 1 - fee y ≤ exp (-(fee y)) := by linarith only [add_one_le_exp (-(fee y))]
  have base : (cap (y+1) + (if y = 0 then exp (-2) else 1) * cap (y-1))/2 ≤
      cap y * (1-fee y) := by
    cases y with
    | zero =>
      have he : exp (-2) ≤ 1/3 := by
        rw [exp_neg,← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 2])
      have hf : √(2:ℝ) ≤ 17/12 := by
        apply le_of_sq_le_sq _ (by norm_num)
        rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        norm_num
      norm_num [cap,fee]
      linarith only [he,hf]
    | succ y =>
      rw [ite_eq_right (Nat.succ_ne_zero _),one_mul,add_comm]
      unfold cap fee
      simpa only [Nat.succ_sub_one,Nat.cast_succ,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
        using sqrt_curve (x := (↑(y+1:ℕ) : ℝ)+1) (by linarith only [Nat.cast_nonneg (α := ℝ) (y+1)])
  have hle := base.trans (mul_le_mul_of_nonneg_left ht (show 0 ≤ cap y by
    unfold cap; positivity))
  have hh := mul_le_mul_of_nonneg_left hle (exp_pos (a+fee y)).le
  rw [mul_left_comm _ (cap y),← exp_add,add_neg_cancel_right] at hh
  rw [mul_comm (cap y)] at hh
  have hp : exp (a + (fee y - 2 * (↑(if y = 0 then 1 else 0 : ℕ) : ℝ))) =
      exp (a+fee y) * (if y = 0 then exp (-2) else 1) := by
    by_cases hz : y = 0
    · rw [ite_eq_left hz,ite_eq_left hz,Nat.cast_one,mul_one,← exp_add]; congr 1; ring
    · simp [hz]
  by_cases hz : y = 0
  · simp only [ite_eq_left hz] at hp hh
    simp only [Nat.cast_one,mul_one] at hp
    subst y; cases o <;> simp [coin,step,charge,hp] at hh ⊢ <;> linarith only [hh]
  · cases o <;> simp [coin,step,charge,hz] at hh ⊢ <;> linarith only [hh]

/-- Drawdown above the running minimum, and the total number of
descending records, in either reading of a fair binary sequence. -/
def bottom (o : Bool) : ℕ → Word → ℕ
  | _, [] => 0
  | y, b :: w => charge o b y + bottom o (step o b y) w

def bill (o : Bool) : ℕ → Word → ℝ
  | _, [] => 0
  | y, b :: w => fee y + bill o (step o b y) w

def Alarm (o : Bool) (y : ℕ) (a : ℝ) (w : Word) : Prop :=
  ∃ p t : Word, p ++ t = w ∧ 0 < a + bill o y p - 2*bottom o y p

def Safe (A : ℝ) (w : Word) : Prop := ∀ (o : Bool) (p t : Word),
    p ++ t = w → bill o 0 p ≤ A + 2*bottom o 0 p

theorem alarm_cons {o b : Bool} {y : ℕ} {a : ℝ} {w : Word} (ha : a ≤ 0)
    (h : Alarm o y a (b :: w)) : Alarm o (step o b y) (a + coin o b y) w := by
  obtain ⟨p,t,he,hp⟩ := h
  cases p with
  | nil => simp only [bill,bottom,Nat.cast_zero,mul_zero,add_zero,sub_zero] at hp
           exact False.elim (ha.not_gt hp)
  | cons c p =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    refine ⟨p,t,rfl,?_⟩
    rw [bill,bottom,Nat.cast_add] at hp
    unfold coin
    linarith only [hp]

theorem alarm_bound (n : ℕ) (o : Bool) (y : ℕ) (a : ℝ) :
    prob n (Alarm o y a) ≤ exp a * cap y := by
  induction n generalizing y a with
  | zero =>
    by_cases ha : a ≤ 0
    · have h : ¬Alarm o y a [] := by
        rintro ⟨p,_,he,hp⟩
        rw [(List.append_eq_nil_iff.mp he).1] at hp
        simp [bill,bottom] at hp
        exact ha.not_gt hp
      change bit (Alarm o y a []) ≤ _
      rw [bit_no h]
      unfold cap
      positivity
    · refine (prob_le _ _).trans (one_le_mul_of_one_le_of_one_le
        (one_le_exp (le_of_not_ge ha)) ?_)
      unfold cap
      exact Real.one_le_sqrt.mpr (by simp)
  | succ n ih =>
    by_cases ha : a ≤ 0
    · rw [prob_step]
      refine le_trans (div_le_div_of_nonneg_right (add_le_add ?_ ?_)
        (by norm_num : (0:ℝ) ≤ 2)) (capital_step y o a)
      · exact le_trans (prob_mono fun _ _ h ↦ alarm_cons ha h) (ih _ _)
      · exact le_trans (prob_mono fun _ _ h ↦ alarm_cons ha h) (ih _ _)
    · refine (prob_le _ _).trans (one_le_mul_of_one_le_of_one_le
        (one_le_exp (le_of_not_ge ha)) ?_)
      unfold cap
      exact Real.one_le_sqrt.mpr (by simp)

theorem unsafe_bound (n : ℕ) (A : ℝ) :
    prob n (fun w ↦ ¬ Safe A w) ≤ 2*exp (-A) := by
  have h : prob n (fun w ↦ ¬ Safe A w) ≤
      prob n (fun w ↦ Alarm false 0 (-A) w ∨ Alarm true 0 (-A) w) := by
    apply prob_mono
    intro w _ hw
    unfold Safe at hw
    push Not at hw
    obtain ⟨o,p,t,ht,hb⟩ := hw
    have hu : Alarm o 0 (-A) w := ⟨p,t,ht,by linarith⟩
    cases o
    · exact .inl hu
    · exact .inr hu
  refine h.trans ((prob_union _ _ _).trans ?_)
  simpa [cap,two_mul] using add_le_add (alarm_bound n false 0 (-A)) (alarm_bound n true 0 (-A))

#print axioms capital_step
#print axioms unsafe_bound
end
end KiwiLean.P5a.Replay
