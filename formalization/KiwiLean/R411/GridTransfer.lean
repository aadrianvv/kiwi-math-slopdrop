import KiwiLean.R411.PacketTransfer
import KiwiLean.R411.WindowComparison

/-! # From integer windows to comparison at all caps below the Chebyshev value -/
namespace KiwiLean.R411.RationalJets
open Spline
variable {n k p q : ℕ} {t : List (ℕ × ℕ)}

theorem gridOK.covers (hn : 2 ≤ n) (hk : k < n) (hq : 0 < q)
    (ht : gridOK n k p q t = true) :
    RationalJets.covers n k (d (n-1) k) (d n k) (p/q) t = true := by
  induction t generalizing p q with
  | nil =>
    have hh : q ≤ p := of_decide_eq_true ht
    rw [RationalJets.covers,decide_eq_true_eq,one_le_div (by positivity)]
    exact_mod_cast hh
  | cons u t ih =>
    obtain ⟨a,b⟩ := u
    rw [gridOK,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨ha,hb,hm,hr⟩,ht⟩ := ht
    have hs : (1:ℚ) ≤ b/10000 := by
      have hh : (10000:ℚ) ≤ b := by exact_mod_cast hb
      linarith
    have hv : 0 < b := by omega
    rw [RationalJets.covers,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · apply hr.transfer hn hk ha hs
      have h' : (1000+(a:ℚ))*10*q ≤ (b:ℚ)*(q+p) := by exact_mod_cast hm
      field_simp
      linarith only [h']
    have h' := ih hv ht
    rw [show (1:ℚ)-(1-a/1000)/(b/10000) = ((b-(1000-a)*10:ℕ):ℚ)/b by
      rw [Nat.cast_sub (by omega : (1000-a)*10 ≤ b),Nat.cast_mul,Nat.cast_sub ha]
      push_cast
      field_simp
      ring]
    exact h'

theorem karlin_grid (hr : k+1 < n) (ht : gridOK n k 0 1 t = true)
    {τ : ℝ} (hl : 0 ≤ τ) (hu : τ ≤ sigma n) : Karlin n k τ := by
  have hh := gridOK.covers (by omega) (by omega) (by omega) ht
  rw [Nat.cast_zero,zero_div] at hh
  have hd : d (n-1) k ≤ d n k := by
    have hp : (1:ℚ) < n := by exact_mod_cast (show 1 < n by omega)
    have hp' : (0:ℚ) < n-1 := by linarith
    rw [←div_le_one (d_pos (by omega) k),d_prev (by omega) (by omega),
      div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℚ) k]
  rw [←min_eq_left hd] at hh
  exact karlin_of_cap hr hl hu (low hr hl hu (d_cast n k).le hh)

#print axioms karlin_grid
end KiwiLean.R411.RationalJets
