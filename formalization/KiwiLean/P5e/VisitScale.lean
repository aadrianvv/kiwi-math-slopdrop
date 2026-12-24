import KiwiLean.P5e.VisitGrid

/-! Explicit all-scale estimate, with an independent probability parameter d.
The threshold grows quadratically in log d; d may be any power of R. -/
namespace KiwiLean.P5e.Visits
open Real MeasureTheory Finset Cooldown
noncomputable section

def spanLog (d : ℕ) := 1 + log (d:ℝ)
def cutoff (d : ℕ) := ⌈400/drop * spanLog d ^ 2⌉₊

variable {d R : ℕ}

theorem span_ge (hd : 0 < d) : 1 ≤ spanLog d :=
  le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hd))

theorem cutoff_pos (hd : 0 < d) : 0 < cutoff d := by
  have hh := zero_lt_one.trans_le (span_ge hd)
  have := drop_pos
  exact Nat.ceil_pos.mpr (by positivity)

theorem lattice_count (m : ℕ) : ((lattice m).card:ℝ) = (2*(m:ℝ)^8+1)^2 := by
  have hh : (axis m).card = 2*m^8+1 := by
    rw [axis,Int.card_Icc]
    have he : (m:ℤ)^8 = ((m^8:ℕ):ℤ) := by norm_cast
    rw [he]
    omega
  simp only [lattice,card_product,hh,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,
    Nat.cast_one]
  ring

theorem lattice_exp (hd : 0 < d) :
    ((lattice (d+1)).card:ℝ) ≤ exp (20 * spanLog d) := by
  have he := span_ge hd
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hh : ((d+1:ℕ):ℝ) ≤ exp (spanLog d) := by
    rw [spanLog,exp_add,exp_log (by positivity),Nat.cast_add,Nat.cast_one]
    linarith only [hd',mul_le_mul_of_nonneg_right (add_one_le_exp 1) (Nat.cast_nonneg (α := ℝ) d)]
  have hs : 2*((d+1:ℕ):ℝ)^8 + 1 ≤ 3*((d+1:ℕ):ℝ)^8 := by
    linarith only [one_le_pow₀ (show (1:ℝ) ≤ ((d+1:ℕ):ℝ) by simp) (n := 8)]
  have hw := hs.trans (mul_le_mul (show 3 ≤ exp (2*spanLog d) by
    linarith only [he,add_one_le_exp (2*spanLog d)])
    (pow_le_pow_left₀ (by positivity) hh _) (by positivity) (exp_pos _).le)
  rw [lattice_count]
  refine (pow_le_pow_left₀ (by positivity) hw 2).trans_eq ?_
  rw [← exp_nat_mul,← exp_add,← exp_nat_mul]
  congr 1
  norm_num
  ring

theorem budget_box (hr : 0 < R) (hu : R ≤ d) :
    0 < budget (1/((R^2:ℕ):ℝ)) ∧ budget (1/((R^2:ℕ):ℝ)) ≤ 5 * spanLog d := by
  have h₀ : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hx : 0 < 1/((R^2:ℕ):ℝ) := by positivity
  have hy : 1/((R^2:ℕ):ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by rw [Nat.cast_pow]; exact one_le_pow₀ h₀) (by positivity)
  have hn := log_nonneg h₀
  have he := log_le_log (show (0:ℝ) < R by positivity) (show (R:ℝ) ≤ d by exact_mod_cast hu)
  have hl := log_le_sub_one_of_pos (show 0 < 1/((R^2:ℕ):ℝ)+1 by positivity)
  have hw : log (1/((R^2:ℕ):ℝ)) = -2 * log (R:ℝ) := by
    rw [one_div,log_inv,Nat.cast_pow,log_pow]
    norm_num
  have hp := log_le_log hx (show 1/((R^2:ℕ):ℝ) ≤ 1/((R^2:ℕ):ℝ)+1 by linarith)
  unfold budget spanLog
  constructor <;> linarith only [hp,hw,hl,hy,he,hn]

theorem cooldown_exp (hr : 0 < R) (hu : R ≤ d) :
    score (1/((R^2:ℕ):ℝ)) ^ cutoff d ≤ exp (-80 * spanLog d) := by
  have hd := hr.trans_le hu
  let b := budget (1/((R^2:ℕ):ℝ))
  obtain ⟨hb,hb'⟩ := budget_box hr hu
  have hp := drop_pos
  have he := zero_lt_one.trans_le (span_ge hd)
  have hs := (score_bounds (refinement (show 0 < R^2 by positivity) (M := 1) (by decide)).1).1
  have hl : score (1/((R^2:ℕ):ℝ)) ≤ exp (-(drop/b)) := by
    unfold score
    change 1 - drop/b ≤ _
    linarith only [add_one_le_exp (-(drop/b))]
  refine (pow_le_pow_left₀ hs hl (cutoff d)).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  have hw : 400/drop * spanLog d^2 ≤ (cutoff d:ℝ) := Nat.le_ceil _
  have hx : 400 * spanLog d^2 ≤ (cutoff d:ℝ)*drop := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp] at hw
    exact hw
  have hb₀ : 0 < b := hb
  have hb₁ : b ≤ 5*spanLog d := hb'
  rw [mul_neg,← mul_div_assoc,← neg_div,div_le_iff₀ hb₀]
  linarith only [hx,mul_le_mul_of_nonneg_right hb₁ he.le]

theorem absorb_lattice (hr : 0 < R) (hu : R ≤ d) :
    ((lattice (d+1)).card:ℝ) *
      (exp 1 * (score (1/((R^2:ℕ):ℝ)) ^ cutoff d * budget (1/((R^2:ℕ):ℝ)))) ≤ 1/(d:ℝ) := by
  have hd := hr.trans_le hu
  have he := span_ge hd
  obtain ⟨hb,hb'⟩ := budget_box hr hu
  have hs := (score_bounds (refinement (show 0 < R^2 by positivity) (M := 1) (by decide)).1).1
  have hp := mul_le_mul (cooldown_exp hr hu)
    (hb'.trans (show 5*spanLog d ≤ exp (5*spanLog d) by
      linarith only [add_one_le_exp (5*spanLog d)])) hb.le (exp_pos _).le
  refine (mul_le_mul (lattice_exp hd) (mul_le_mul_of_nonneg_left hp (exp_pos 1).le)
    (mul_nonneg (exp_pos _).le (mul_nonneg (pow_nonneg hs _) hb.le)) (exp_pos _).le).trans ?_
  have hi : 1/(d:ℝ) = exp (-log (d:ℝ)) := by rw [one_div,exp_neg,exp_log (by positivity)]
  rw [← exp_add,← exp_add,← exp_add,hi,exp_le_exp]
  unfold spanLog at *
  linarith

#print axioms absorb_lattice
end
end KiwiLean.P5e.Visits