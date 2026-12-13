module

public import KiwiLean.P16a.ColorsThinning
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Margins for selecting two colors at a nonconstant growth factor. -/
@[expose] public section
namespace KiwiLean.P16a.Tilted
open Real

private lemma prime_bound {J L x r : ℝ} (hL : L = exp J) (hr : 0 < r)
    (hx : 10000 ≤ x) :
    10*exp x/x ≤ exp (x-J+10+r+|x-L/r|/10000) := by
  have hp : 0 < x := by linarith
  have hl : 0 < L := hL.symm ▸ exp_pos J
  have h := log_le_sub_one_of_pos (show 0 < L/r/x by positivity)
  rw [log_div (by positivity) hp.ne', log_div hl.ne' hr.ne',
    show log L = J by rw [hL,log_exp]] at h
  have he : L/r/x - 1 ≤ |x-L/r|/10000 := by
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    linarith [neg_le_abs (x-L/r), mul_le_mul_of_nonneg_left hx (abs_nonneg (x-L/r))]
  apply (log_le_log_iff (by positivity) (exp_pos _)).mp
  rw [log_div (by positivity) hp.ne', log_mul (by norm_num) (exp_pos _).ne',
    log_exp, log_exp]
  linarith [log_le_sub_one_of_pos hr, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

lemma color_bound {X D E : ℝ} {k m v : ℕ} (hk : 0 < k) (hv : 0 < v)
    (hm : exp X ≤ (m:ℝ)/k) (ha : (v:ℝ) ≤ exp E)
    (h₁ : D ≤ X) (h₂ : D+E ≤ 2*X) :
    exp (D-100) ≤ colorBound m v k := by
  have hp : 0 < (k:ℝ) := by positivity
  have h : 16*exp (D-100) ≤ exp D := by
    calc
      _ ≤ exp 100 * exp (D-100) :=
        mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 100]) (exp_pos _).le
      _ = exp D := by rw [← exp_add]; congr 1; ring
  refine le_min ?_ ?_
  · have h₃ := h.trans ((exp_le_exp.mpr h₁).trans hm)
    rw [le_div_iff₀ hp] at h₃
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_pos (exp_pos (D-100)) hp]
  · have h₃ : 16*exp (D-100)*v ≤ ((m:ℝ)/k)^2 := by
      calc
        _ ≤ exp D * exp E := mul_le_mul h ha (Nat.cast_nonneg _) (exp_pos _).le
        _ ≤ exp (2*X) := by rw [← exp_add]; exact exp_le_exp.mpr h₂
        _ = exp X ^ 2 := by rw [two_mul,exp_add,sq]
        _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le hm _
    rw [div_pow,le_div_iff₀ (by positivity)] at h₃
    rw [le_div_iff₀ (by positivity)]
    linarith

/-- The extra margin pays both for coloring and for the depth-dependent
density in the growth argument. -/
theorem color {L J d A B M : ℝ} {r k m v w R ℓ : ℕ}
    (hL : L = exp J) (hJ : 10^6 ≤ J) (hd : J/2 ≤ d) (hab : B ≤ A)
    (hb : d+10000 ≤ B) (hr : 3 ≤ r)
    (hM : 2000*(r:ℝ) + (|A-L/r|+|B-L/r|)/1000 + B/(100*d) ≤ M)
    (hD : d+12000 ≤ B-J+M) (hk : 0 < k) (hv : 0 < v)
    (hm : exp ((A+B)/2-J+M) ≤ (m:ℝ)/k)
    (ha : (v:ℝ) ≤ 10*exp A/A) (hw : (w:ℝ) ≤ 10*exp B/B)
    (hR : (R:ℝ) ≤ exp (d+11000)) (hℓ : 1000*d ≤ (ℓ:ℝ)) :
    let ρ := exp (1+B/(200*d))
    2 ≤ ρ ∧ 2*(w:ℝ) < ρ^ℓ ∧ 4*ρ*(w:ℝ) ≤ colorBound m v k ∧
      16*(R:ℝ) ≤ colorBound m v k := by
  intro ρ
  have hd₀ : 0 < d := by linarith
  have hb₀ : 0 < B := by linarith
  have hr' : 3 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr₀ : 0 < (r:ℝ) := by linarith
  have hx := abs_nonneg (A-L/r)
  have hy := abs_nonneg (B-L/r)
  have hp : 0 < B/(200*d) := by positivity
  have hscale : B/(100*d) = 2*(B/(200*d)) := by field_simp; ring
  have hv' := ha.trans (prime_bound hL hr₀ (by linarith))
  have hc : exp (B-J+M-100) ≤ colorBound m v k :=
    color_bound hk hv hm hv' (by linarith) (by linarith)
  refine ⟨?_, ?_, le_trans ?_ hc, le_trans ?_ hc⟩
  · unfold ρ
    linarith [add_one_le_exp (1+B/(200*d))]
  · have hwb : 2*(w:ℝ) ≤ exp B := by
      rw [le_div_iff₀ hb₀] at hw
      linarith [mul_le_mul_of_nonneg_left (by linarith : 20 ≤ B)
        (Nat.cast_nonneg (α := ℝ) w)]
    have he : 1000*d * (1+B/(200*d)) = 1000*d + 5*B := by field_simp; ring
    unfold ρ
    rw [← exp_nat_mul]
    exact hwb.trans_lt (exp_lt_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right hℓ (by positivity : 0 ≤ 1+B/(200*d))]))
  · calc
      _ ≤ exp 4 * ρ * exp (B-J+10+r+|B-L/r|/10000) := by
        apply mul_le_mul _ (hw.trans (prime_bound hL hr₀ (by linarith)))
          (Nat.cast_nonneg _) (by unfold ρ; positivity)
        exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 4]) (exp_pos _).le
      _ ≤ _ := by
        unfold ρ
        rw [← exp_add, ← exp_add]
        exact exp_le_exp.mpr (by linarith)
  · calc
      _ ≤ exp 16 * exp (d+11000) := mul_le_mul
        (by linarith [add_one_le_exp 16]) hR (Nat.cast_nonneg _) (exp_pos _).le
      _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)

end KiwiLean.P16a.Tilted
