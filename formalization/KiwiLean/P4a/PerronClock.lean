import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-! A multiplicative positive contraction on the strictly positive
half-line is a real exponential. No continuity at zero is needed. -/
namespace KiwiLean.P4a.Perron
open Real
noncomputable section

variable {a : ℝ → ℝ}

private theorem nat_mul (ha : ∀ s t, 0 < s → 0 < t → a (s+t) = a s + a t)
    {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    a (n*x) = n*a x := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · simp [h]
    have hn' := Nat.pos_of_ne_zero h
    rw [Nat.cast_succ,add_mul,one_mul,ha _ _ (by positivity) hx,ih hn',add_mul,one_mul]

private theorem ratio (ha : ∀ s t, 0 < s → 0 < t → a (s+t) = a s + a t)
    (hp : ∀ t, 0 < t → 0 ≤ a t) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * a x ≤ x * a y := by
  by_contra! h
  have hd := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (y * a y / (y * a x - x * a y))
  have hn' : 0 < n := Nat.cast_pos (α := ℝ) |>.mp
    (lt_of_le_of_lt (div_nonneg (mul_nonneg hy.le (hp _ hy)) hd.le) hn)
  let m := ⌊(n:ℝ)*x/y⌋₊+1
  have hm : 0 < m := Nat.succ_pos _
  have h₁ : (n:ℝ)*x < m*y := by
    rw [← div_lt_iff₀ hy]
    simpa only [m,Nat.cast_succ] using Nat.lt_floor_add_one ((n:ℝ)*x/y)
  have h₂ : (m:ℝ)*y ≤ (n:ℝ)*x+y := by
    rw [show (m:ℝ) = ⌊(n:ℝ)*x/y⌋₊ + (1:ℝ) by simp [m],add_mul,one_mul]
    exact add_le_add_left ((le_div_iff₀ hy).mp (Nat.floor_le (by positivity))) _
  have h₃ : (n:ℝ)*a x ≤ m*a y := by
    rw [← nat_mul ha hx hn',← nat_mul ha hy hm]
    have he := ha _ _ (by positivity : 0 < (n:ℝ)*x) (sub_pos.mpr h₁)
    rw [show (n:ℝ)*x+(m*y-n*x)=m*y by ring] at he
    rw [he]
    exact le_add_of_nonneg_right (hp _ (sub_pos.mpr h₁))
  linarith only [(div_lt_iff₀ hd).mp hn,mul_le_mul_of_nonneg_right h₂ (hp _ hy),
    mul_le_mul_of_nonneg_left h₃ hy.le]

theorem clock {m : ℝ → ℝ} (hm : ∀ s t, 0 < s → 0 < t → m (s+t) = m s * m t)
    (hp : ∀ t, 0 < t → 0 < m t) (hb : ∀ t, 0 < t → m t ≤ 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ ∀ t, 0 < t → exp (θ*t) * m t = 1 := by
  let f := fun t ↦ -log (m t)
  have ha (s t) (hs : 0 < s) (ht : 0 < t) : f (s+t) = f s + f t := by
    unfold f
    rw [hm s t hs ht,log_mul (hp _ hs).ne' (hp _ ht).ne',neg_add]
  have hz (t) (ht : 0 < t) : 0 ≤ f t :=
    neg_nonneg.mpr (log_nonpos (hp t ht).le (hb t ht))
  refine ⟨f 1,hz 1 zero_lt_one,?_⟩
  intro t ht
  have he : f 1*t = f t := by
    linarith only [ratio ha hz ht zero_lt_one,ratio ha hz zero_lt_one ht]
  rw [he]
  unfold f
  rw [exp_neg,exp_log (hp t ht),inv_mul_cancel₀ (hp t ht).ne']

#print axioms clock
end
end KiwiLean.P4a.Perron
