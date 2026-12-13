import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Finite algebra bounds for the intermediate vertices of the P6c degree simplex. -/

namespace KiwiLean.P6c

private theorem deficitPower_step (D : ℝ) (hD : 0 ≤ D) (hD' : D < 1)
    (n : ℕ) (hn : 1 ≤ n) :
    (1-D/(n:ℝ))^n ≤ (1-D/(↑(n+1):ℝ))^(n+1) := by
  let a := 1-D/(n:ℝ)
  let b := 1-D/(↑(n+1):ℝ)
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hn1R : (0:ℝ) < ↑(n+1) := by positivity
  have hnOne : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := sub_pos.mpr ((div_lt_iff₀ hnR).mpr (by linarith))
  have hab : a ≤ b := by
    dsimp [a,b]
    rw [Nat.cast_add,Nat.cast_one]
    exact sub_le_sub_left (div_le_div_of_nonneg_left hD hnR (by linarith)) _
  have hb : 0 < b := ha.trans_le hab
  have hDmul : (n:ℝ)*(b-a)*b ≥ a*(1-b) := by
    have H : (n:ℝ)*(b-a) = 1-b := by
      dsimp [a,b]
      push_cast
      field_simp
      ring
    rw [H]
    have hb1 : b ≤ 1 := sub_le_self _ (div_nonneg hD hn1R.le)
    calc
      a*(1-b) = (1-b)*a := mul_comm _ _
      _ ≤ (1-b)*b := mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hb1)
  let x := (b-a)/a
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hab) ha.le
  have hbax : b = (1+x)*a := by dsimp [x]; field_simp [ha.ne']; ring
  have hb1 : 1 ≤ (1+(n:ℝ)*x)*b := by
    dsimp [x]
    have H : (1+(n:ℝ)*((b-a)/a))*b*a = a*b+(n:ℝ)*(b-a)*b := by
      field_simp
    apply (le_of_mul_le_mul_right ?_ ha)
    rw [one_mul,H]
    nlinarith only [hDmul]
  calc
    a^n = 1 * a^n := (one_mul _).symm
    _ ≤ ((1+(n:ℝ)*x)*b)*a^n := mul_le_mul_of_nonneg_right hb1 (pow_nonneg ha.le _)
    _ ≤ ((1+x)^n*b)*a^n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (one_add_mul_le_pow (show (-2:ℝ) ≤ x by linarith) n) hb.le)
        (pow_nonneg ha.le _)
    _ = b * ((1+x)^n*a^n) := by ring
    _ = b^(n+1) := by rw [← mul_pow, ← hbax, pow_succ']

private theorem inversePower_lower (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) (r : ℕ) :
    1+(r:ℝ)*x+(r:ℝ)*((r:ℝ)+1)*x^2/2 ≤ (1-x)⁻¹ ^ r := by
  have hp : 0 < 1-x := by linarith
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show (1-x)⁻¹ ^ (r+1) = ((1-x)⁻¹ ^ r) / (1-x) by rw [pow_succ, div_eq_mul_inv]]
    apply (le_div_iff₀ hp).mpr
    apply le_trans _ ih
    push_cast
    have H := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (r:ℝ)+1 by positivity)
      (show (0:ℝ) ≤ (r:ℝ)+2 by positivity)) (pow_nonneg hx 3)
    nlinarith only [H]

private theorem inverseDeficitPower_le_square (D : ℝ) (hD : 0 ≤ D) (hD' : D < 1)
    (s : ℕ) (hs : 2 ≤ s) :
    (1-D/(s:ℝ))⁻¹ ^ s ≤ (1-D/2)⁻¹ ^ 2 := by
  have hy : 0 < 1-D/2 := by linarith
  have h : (1-D/2)^2 ≤ (1-D/(s:ℝ))^s := by
    induction s, hs using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => exact ih.trans (deficitPower_step D hD hD' k (by omega))
  simpa only [inv_pow] using (inv_anti₀ (pow_pos hy 2) h)

/-- An intermediate vertex loses to the balanced vertex whenever its leading
value satisfies the initial-run chord bound. The combinatorial identification
of that value is a separate step. This comparison uses only finite algebra. -/
theorem intermediate_endpoint_gap (D F : ℝ) (hD : 0 < D) (hD' : D < 1)
    (s r : ℕ) (hs : 2 ≤ s) (hsr : s < r)
    (hF : F ≤ (1+(1-D/(s:ℝ))⁻¹ ^ s)/2) :
    F < (1-D/(r:ℝ))⁻¹ ^ r := by
  have hmid := inverseDeficitPower_le_square D hD.le hD' s hs
  have hy : 0 < 1-D/2 := by linarith
  have hsq : 0 < (1-D/2)^2 := pow_pos hy _
  have hpoly : (1-D/2)⁻¹ ^ 2 ≤ 1+D+2*D^2 := by
    rw [inv_pow, ← one_div]
    apply (div_le_iff₀ hsq).mpr
    have H := mul_nonneg (mul_nonneg (sq_nonneg D) (show 0 ≤ 1-D by linarith))
      (show 0 ≤ 5-2*D by linarith)
    nlinarith only [H]
  have hr : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let x := D/(r:ℝ)
  have hx : 0 ≤ x := div_nonneg hD.le hr.le
  have hx' : x < 1 := (div_lt_one hr).mpr (hD'.trans_le (by exact_mod_cast (show 1≤r by omega)))
  have hb := inversePower_lower x hx hx' r
  have hDx : (r:ℝ)*x = D := by dsimp [x]; field_simp
  have hbal : 1+D+D^2/2 ≤ 1+(r:ℝ)*x+(r:ℝ)*((r:ℝ)+1)*x^2/2 := by
    rw [← hDx]
    nlinarith only [mul_nonneg hr.le (sq_nonneg x)]
  have hgap : 1+D/2+D^2 < 1+D+D^2/2 := by
    nlinarith only [mul_pos hD (sub_pos.mpr hD')]
  exact (show F ≤ 1+D/2+D^2 by linarith [hmid.trans hpoly]).trans_lt
    (hgap.trans_le (hbal.trans hb))

#print axioms intermediate_endpoint_gap
end KiwiLean.P6c
