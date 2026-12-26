import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The circumradius of the Voronoi hexagon, and the obstruction on a
vertical through an actual boundary lattice center, with no row-parity
assumption. The two distances meet at exactly 1/√3 of a mesh. -/
namespace KiwiLean.R404.HoneycombRadius
open Real

theorem form_ge_row (m n:ℤ) : |n| ≤ m^2+m*n+n^2 := by
  by_cases z:n=0
  · subst n
    simpa using sq_nonneg m
  have pos : 0 < m^2+m*n+n^2 :=
    by nlinarith only [sq_nonneg (2*m+n),sq_pos_of_ne_zero z]
  have low : 3*n^2 ≤ 4*(m^2+m*n+n^2) := by nlinarith only [sq_nonneg (2*m+n)]
  by_cases h : 0 ≤ n
  · rw [abs_of_nonneg h]
    by_cases h' : n=1
    · omega
    · have a:0≤n*(n-2):=mul_nonneg h (by omega)
      nlinarith only [low,a,h]
  · rw [abs_of_neg (lt_of_not_ge h)]
    by_cases h' : n=(-1)
    · omega
    · have a:0≤(-n)*(-n-2):=mul_nonneg (by omega) (by omega)
      nlinarith only [low,a,show n≤0 by omega]

theorem vertical_square (m n:ℤ)(t:ℝ):
    ((m:ℝ)+n/2)^2+(t-Real.sqrt 3*n/2)^2 =
       t^2+((m:ℝ)^2+m*n+(n:ℝ)^2) -(Real.sqrt 3*t)*(n:ℝ) := by
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  calc _ = t^2+((m:ℝ)^2+m*n+(n:ℝ)^2)-(Real.sqrt 3*t)*(n:ℝ) +
          ((Real.sqrt 3)^2-3)*(n:ℝ)^2/4 := by ring
       _ = _ := by rw [hs];ring

theorem closed_vertical (m n:ℤ){t:ℝ}(ht:abs (Real.sqrt 3*t)≤1):
    t^2 ≤ ((m:ℝ)+n/2)^2+(t-Real.sqrt 3*n/2)^2 := by
  rw [vertical_square]
  have C:abs (Real.sqrt 3*t*(n:ℝ)) ≤ abs (n:ℝ):=by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (abs_nonneg (n:ℝ))
  have L:abs (n:ℝ) ≤ (m:ℝ)^2+m*n+(n:ℝ)^2:=by exact_mod_cast form_ge_row m n
  linarith only [L,C,le_abs_self (Real.sqrt 3*t*(n:ℝ))]

/-- Every nonzero competitor on the triangular lattice is strictly
further from (0,t) than the origin in the whole open vertical slit. -/
theorem clear_vertical {m n:ℤ} (h:m≠0 ∨ n≠0) {t:ℝ} (ht:|Real.sqrt 3*t|<1) :
    t^2 < ((m:ℝ)+n/2)^2+(t-Real.sqrt 3*n/2)^2 := by
  rw [vertical_square]
  by_cases hn : n=0
  · subst n
    have hm : (m:ℝ)≠0 := by exact_mod_cast h.resolve_right (by simp)
    simpa using (sq_pos_of_ne_zero hm)
  · have abspos:0< |(n:ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
    have nl : |Real.sqrt 3*t*(n:ℝ)|< |(n:ℝ)| := by
      rw [abs_mul]
      simpa only [one_mul] using mul_lt_mul_of_pos_right ht abspos
    have row:|(n:ℝ)|≤(m:ℝ)^2+m*n+(n:ℝ)^2:=by exact_mod_cast form_ge_row m n
    linarith only [row,nl,le_abs_self (Real.sqrt 3*t*(n:ℝ))]

/-- Six neighbor halfspaces suffice; the bound is sharp. -/
theorem circumradius_sq (a b:ℝ) (h0:|a|≤1/2)
    (h1:|a+Real.sqrt 3*b|≤1)(h2:|-a+Real.sqrt 3*b|≤1):
    a^2+b^2≤1/3:=by
  have S:(Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have H: |a|+|Real.sqrt 3*b|≤1 := by
    obtain ⟨hl,hr⟩:=abs_le.mp h1
    obtain ⟨hl',hr'⟩:=abs_le.mp h2
    rcases le_total 0 a with ha|ha <;>
      rcases le_total 0 (Real.sqrt 3*b) with hb|hb
    · rwa [abs_of_nonneg ha,abs_of_nonneg hb]
    · rw [abs_of_nonneg ha,abs_of_nonpos hb]; linarith
    · rw [abs_of_nonpos ha,abs_of_nonneg hb];linarith
    · rw [abs_of_nonpos ha,abs_of_nonpos hb];linarith
  have B := (sq_le_sq₀ (abs_nonneg (Real.sqrt 3*b)) (show 0≤1-|a| by linarith only [h0])).mpr
    (show |Real.sqrt 3*b|≤1-|a| by linarith only [H])
  rw [sq_abs,mul_pow,S] at B
  have P:0≤ |a| *(1/2-|a|):=mul_nonneg (abs_nonneg a) (sub_nonneg.mpr h0)
  nlinarith only [sq_abs a,B,P]

#print axioms clear_vertical
#print axioms circumradius_sq
end KiwiLean.R404.HoneycombRadius
