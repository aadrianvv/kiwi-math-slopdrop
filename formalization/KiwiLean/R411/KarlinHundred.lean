import KiwiLean.R411.KarlinShort
import KiwiLean.R411.KarlinAllOrders
import KiwiLean.R411.TerminalQuadrature

/-! # Karlin's endpoint conjecture for all orders and caps when n ≥ 100 -/
namespace KiwiLean.R411
open Set Terminal
open Spline (sigma D D_step)

variable {n k : ℕ} {τ : ℝ}

theorem fourth_D (hn : 100 ≤ n) : 0.035*sigma n ≤ D n (n-4) := by
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < sigma n := by unfold sigma; positivity
  have he := D_step (by omega : n-4 < n)
  rw [show n-4+1=n-3 by omega,Nat.cast_sub (by omega : 4 ≤ n),Nat.cast_ofNat] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 8*n-16 by linarith)
  linarith only [he,mul_le_mul_of_nonneg_left (third_D_of_hundred hn) (show (0:ℝ) ≤ 2*n-7 by linarith),
    mul_le_mul_of_nonneg_right hn' hs.le,hs]

theorem fourth_low (hn : 100 ≤ n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n) :
    StationaryCap n (n-4) τ := by
  intro F d hf hd hz
  obtain ⟨G,v,hg,hv,hz',he⟩ := stationary_localize (by omega) (by norm_num) hf
    (a := 0) ⟨hd.1.le,by linarith [hd.2]⟩ (by norm_num) hz
  rw [sub_zero] at hv
  rw [show n-4+1=n-3 by omega] at hz'
  have h := fourth_interior hn hl hg hv hz'
  obtain ⟨H,hh,hH,hH'⟩ := terminal_cap_pair hn (by omega) hl hu (fourth_D hn)
  refine ⟨H,hh,he.le.trans (h.trans ?_)⟩
  have hs : 0 < sigma n := by unfold sigma; positivity
  rw [show 0.006*sigma n/n = 0.006*(sigma n/n) by ring]
  linarith only [hH,hH',hl,show 0 ≤ sigma n/n by positivity]

theorem karlin_hundred (hn : 100 ≤ n) (hk : 1 ≤ k) (hr : k < n) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
      pointSup n k τ 1 = pointSup n k τ (-1) := by
  by_cases hs : k+5 ≤ n
  · exact karlin_through_n_minus_five hn hk hs hτ
  rcases (show k = n-1 ∨ k = n-2 ∨ k = n-3 ∨ k = n-4 by omega) with rfl|rfl|rfl|rfl
  · exact karlin_penultimate_of_hundred hn hτ
  · exact karlin_second_last_of_hundred hn hτ
  · exact karlin_third_last_of_hundred hn hτ
  rcases le_total (sigma n) τ with ht|ht
  · exact short_high hn (by omega) (by omega) ht
  exact karlin_of_cap (by omega) hτ ht (fourth_low hn hτ ht)

#print axioms karlin_hundred
end KiwiLean.R411
