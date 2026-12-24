import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

namespace KiwiLean.P3a
open PowerSeries Polynomial

theorem fixed_mahler_series_constant {β : ℕ} (hβ : 1 < β) (F : ℤ⟦X⟧)
    (h0 : PowerSeries.constantCoeff F = 1)
    (hF : F = PowerSeries.expand β (by omega) F) : F = 1 := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · simp [hn,PowerSeries.coeff_zero_eq_constantCoeff,h0]
    · have h := congrArg (PowerSeries.coeff n) hF
      rw [PowerSeries.coeff_expand] at h
      rw [h]
      by_cases hdiv : β ∣ n
      · have hb := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hβ
        have hne : n/β ≠ 0 := by
          obtain ⟨k,hk⟩ := hdiv
          rw [hk,Nat.mul_div_cancel_left _ (by omega : 0 < β)]
          exact fun h => hn (by simp [hk,h])
        simp [hdiv,ih _ hb,PowerSeries.coeff_one,hn,hne]
      · simp [hdiv,PowerSeries.coeff_one,hn]

/-- Equality of dilation ratios determines a constant-one series,
even if the polynomial equation is cross-multiplied. -/
theorem equal_mahler_cross_ratio {β : ℕ} (hβ : 1 < β)
    (F G : ℤ⟦X⟧) (hF : PowerSeries.constantCoeff F = 1)
    (hG : PowerSeries.constantCoeff G = 1)
    (h : F * PowerSeries.expand β (by omega) G =
      G * PowerSeries.expand β (by omega) F) : F = G := by
  let βh : β ≠ 0 := by omega
  let I := PowerSeries.invOfUnit G 1
  let D := F*I
  have hI : G*I=1 := PowerSeries.mul_invOfUnit G 1 hG
  have hIβ : PowerSeries.expand β βh G * PowerSeries.expand β βh I = 1 := by
    simpa only [map_mul,map_one] using congrArg (PowerSeries.expand β βh) hI
  have hD0 : PowerSeries.constantCoeff D = 1 := by simp [D,I,hF]
  have hD : D = PowerSeries.expand β βh D := by
    change F*I = PowerSeries.expand β βh (F*I)
    rw [map_mul]
    calc
      _ = (F*PowerSeries.expand β βh G) * I * PowerSeries.expand β βh I := by
        calc
          _ = F*I*(PowerSeries.expand β βh G * PowerSeries.expand β βh I) := by rw [hIβ,mul_one]
          _ = _ := by ring
      _ = PowerSeries.expand β βh F * PowerSeries.expand β βh I := by
        rw [h]
        calc
          _ = (G*I)*(PowerSeries.expand β βh F * PowerSeries.expand β βh I) := by ring
          _ = _ := by rw [hI,one_mul]
  have h1 := fixed_mahler_series_constant hβ D hD0 hD
  have H := congrArg (fun U : ℤ⟦X⟧ => U*G) h1
  change F*I*G = 1*G at H
  rwa [mul_assoc,mul_comm I G,hI,mul_one,one_mul] at H

#print axioms equal_mahler_cross_ratio
end KiwiLean.P3a
