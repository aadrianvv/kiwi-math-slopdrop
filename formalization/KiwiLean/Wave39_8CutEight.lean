module

public import KiwiLean.Wave39_8Support

/-! The degree-eight cut gives an analytic obstruction to 302 edges on 70 vertices. -/

@[expose] public section
namespace KiwiLean.Wave39_8

/-- The high-side ordered-pair budget is inconsistent with the degree-eight cut demand.
Here `l` and `h` are the low and high sizes, `D` is the high degree sum, and `e` is
the number of edges crossing the cut. -/
theorem cut_eight_impossible {l h D e : ℕ}
    (hsize : l + h = 70) (hcrossL : e ≤ 8*l) (hcrossH : e ≤ D)
    (hdegree : 604 ≤ D + 8*l) (hdemand : 98 + 3*l ≤ e)
    (hpair : balancedTwo h (D-e) + balancedTwo l e ≤ (h : ℤ)*((h : ℤ)-1)) : False := by
  have hl : 20 ≤ l := by omega
  have hl₀ : 0 < l := by omega
  have hs : (l : ℤ) + (h : ℤ) = 70 := by exact_mod_cast hsize
  have hd : 604 ≤ (D : ℤ) + 8*(l : ℤ) := by exact_mod_cast hdegree
  have he : 98 + 3*(l : ℤ) ≤ (e : ℤ) := by exact_mod_cast hdemand
  have hsub : ((D-e : ℕ) : ℤ) = (D : ℤ) - (e : ℤ) := Int.ofNat_sub hcrossH
  have hquad : (h : ℤ)*((h : ℤ)-1) = (70-(l : ℤ))*(69-(l : ℤ)) := by
    rw [show (h : ℤ) = 70 - (l : ℤ) by omega]
    ring
  by_cases hl₂₅ : l ≤ 25
  · have hpos := mul_nonneg (show 0 ≤ (l : ℤ) - 20 by omega)
      (show 0 ≤ 25 - (l : ℤ) by omega)
    have hh := balancedTwo_support (t := h) (e := D-e) (by omega) 5
    have hL := balancedTwo_support (t := l) (e := e) hl₀ 7
    rw [hsub] at hh
    rw [hquad] at hpair
    nlinarith only [hpos, hh, hL, hpair, hs, hd, he]
  · by_cases hl₃₈ : l ≤ 38
    · have hpos := mul_nonneg (show 0 ≤ (l : ℤ) - 26 by omega)
        (show 0 ≤ 39 - (l : ℤ) by omega)
      have hh := balancedTwo_support (t := h) (e := D-e) (by omega) 4
      have hL := balancedTwo_support (t := l) (e := e) hl₀ 6
      rw [hsub] at hh
      rw [hquad] at hpair
      nlinarith only [hpos, hh, hL, hpair, hs, hd, he]
    · have hh : 0 ≤ balancedTwo h (D-e) := by
        by_cases hz : h = 0
        · simp [hz, balancedTwo]
        · simpa only [mul_zero, zero_mul, sub_zero] using
            (balancedTwo_support (t := h) (e := D-e) (by omega) 0)
      have hL := balancedTwo_support (t := l) (e := e) hl₀ 5
      have hcap : (h : ℤ)*((h : ℤ)-1) ≤ 930 := by
        have hn : 0 ≤ (h : ℤ) := by omega
        have hu : (h : ℤ) ≤ 31 := by omega
        have hprod := mul_nonneg hn (sub_nonneg.mpr hu)
        nlinarith only [hu, hprod]
      linarith only [hh, hL, hpair, hcap, he]

#print axioms cut_eight_impossible

end KiwiLean.Wave39_8
