import KiwiLean.R411.RootSamples
import KiwiLean.R411.TerminalJets

/-! # A stationary cubic using Tₙ and Tₙ′ -/
noncomputable section
namespace KiwiLean.R411.Third
open Set Polynomial Polynomial.Chebyshev Alternation Terminal
open Spline (sigma)
variable {n : ℕ} {x τ B : ℝ} {F : ℝ → ℝ}

def offset (n : ℕ) := 1/(4*((n:ℝ)-1))
def cancel (n : ℕ) (x : ℝ) := x/2-offset n/x
def error (n : ℕ) (x : ℝ) := x^3/12+(offset n)^2/x

theorem cubic_jet (hn : 4 ≤ n) (x : ℝ) :
    (derivative^[n-3] (T ℝ n)).eval x = sigma n*(x^3/6 - offset n*x) := by
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < (n:ℝ)-1 := by linarith
  have he := one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) n (n-3) x
  have h2 := quadratic_eval (show 0 < n-1 by omega) x
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_one,show n-1-1=n-2 by omega] at h2
  rw [show n-3+2 = n-1 by omega,show n-3+1=n-2 by omega,
    penultimate_eval (by omega),h2] at he
  push_cast [Nat.cast_sub (by omega : 3 ≤ n)] at he
  apply mul_left_cancel₀ (show (6*(n:ℝ)-9) ≠ 0 by linarith)
  unfold offset
  field_simp at he ⊢
  linarith only [he]

theorem cubic_data (hn : 4 ≤ n) (hx : 0 < x) :
    (derivative^[n-3] (T ℝ n)).eval x +
      -cancel n x*(derivative^[n-3+1] (T ℝ n)).eval x = -(sigma n*error n x) ∧
    (derivative^[n-3+1] (T ℝ n)).eval x +
      -cancel n x*(derivative^[n-3+1+1] (T ℝ n)).eval x = 0 := by
  have h2 := quadratic_eval (show 0 < n-1 by omega) x
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_one,show n-1-1=n-2 by omega] at h2
  rw [show n-3+1+1 = n-1 by omega,show n-3+1=n-2 by omega,
    penultimate_eval (by omega),h2,cubic_jet hn]
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < (n:ℝ)-1 := by linarith
  unfold cancel error offset
  constructor <;> field_simp <;> ring

theorem compare (hn : 4 ≤ n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n)
    (hf : JetClass n τ (-1) 1 F) (hx : x ∈ Ioc (0:ℝ) 1)
    (hz : iteratedDeriv (n-3+1) F x = 0)
    (hB : τ*error n x ≤ B)
    (hC : sigma n*error n x ≤ B ∨ sigma n*error n x ≤ cancel n x*n*B) :
    |iteratedDeriv (n-3) F x| ≤ B := by
  by_contra! h
  have hp := hx.1
  have hs : 0 < sigma n := by unfold sigma; positivity
  have he : 0 < error n x := by unfold error; positivity
  have hb : 0 ≤ B := (mul_nonneg hl he.le).trans hB
  have hd := hb.trans_lt h
  let r := -(sigma n*error n x)/iteratedDeriv (n-3) F x
  have hr : |r| = sigma n*error n x/|iteratedDeriv (n-3) F x| := by
    unfold r
    rw [abs_div,abs_neg,abs_of_pos (by positivity)]
  have hr' : |r| * τ ≤ sigma n := by
    rw [hr,div_mul_eq_mul_div,div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left (hB.trans h.le) hs.le]
  have hh : Samples (perturb n F r (-cancel n x)) n := by
    rcases hC with hc|hc
    · exact alternating (by omega) (hf.mono hu) (by rw [hr,div_lt_one hd]; exact hc.trans_lt h) _
    have hc' : 0 < cancel n x*n := pos_of_mul_pos_left ((mul_pos hs he).trans_le hc) hb
    exact root_samples hf (by
      rw [hr,div_lt_iff₀ hd]
      exact hc.trans_lt (mul_lt_mul_of_pos_left h hc'))
  apply excludes_double (k := n-3) hh (smooth_perturb (hf.mono hu) _ _) (by omega)
    (top_comparison (by omega) hf hu hr' _) ⟨by linarith,hx.2⟩
  · rw [jet (hf.mono hu) (by omega),(cubic_data hn hp).1]
    unfold r
    rw [div_mul_cancel₀ _ (abs_pos.mp hd),sub_self]
  rw [jet (hf.mono hu) (by omega),(cubic_data hn hp).2,hz,mul_zero,sub_zero]

#print axioms compare
end KiwiLean.R411.Third
