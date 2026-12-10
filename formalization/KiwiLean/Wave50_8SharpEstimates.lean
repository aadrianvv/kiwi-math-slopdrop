module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Uniform numerical estimates for the interior-turn and fringe constructions
in the elementary sharp-rate proof of Wave 50.8. -/
public section

namespace KiwiLean.Wave50_8SharpEstimates

open Nat

/-- A common constant for the quadratic and cubic comparisons. -/
def sharpConstant : ℕ := 2 ^ 100

theorem sharpConstant_pos : 0 < sharpConstant := by decide

theorem twenty_le_sharpConstant : 20 ≤ sharpConstant := by decide

/-- One summand in Vandermonde's identity. -/
theorem choose_mul_choose_le_add_choose (n m a b : ℕ) :
    n.choose a * m.choose b ≤ (n + m).choose (a + b) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => n.choose ij.1 * m.choose ij.2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_antidiagonal.mpr (show (a,b).1 + (a,b).2 = a + b from rfl))

/-- Choosing a fixed number from each of (d) equal parts. -/
theorem choose_pow_le_scaled (n a d : ℕ) : (n.choose a) ^ d ≤ (d * n).choose (d * a) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ ih).trans (choose_mul_choose_le_add_choose _ _ _ _)

private theorem choose_le_toward_middle {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    simp [ha]
  | succ b ih =>
    by_cases h : a = b + 1
    · simp [h]
    · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Binomial coefficients bounded away from either end dominate the coefficient
at that distance from the end. -/
theorem choose_le_of_sides {n a r : ℕ} (ha : r ≤ a) (hb : a + r ≤ n) :
    n.choose r ≤ n.choose a := by
  by_cases h : a ≤ n / 2
  · exact choose_le_toward_middle ha h
  · rw [← Nat.choose_symm (show a ≤ n by omega)]
    exact choose_le_toward_middle (by omega) (by omega)

private theorem pow_le_factorial_choose {n r x : ℕ} (h : x + r ≤ n + 1) :
    x ^ r ≤ r ! * n.choose r := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact (Nat.pow_le_pow_left (show x ≤ n + 1 - r by omega) r).trans
    (n.pow_sub_le_descFactorial r)

private theorem small_power_le_two_pow {d p : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 3) (hd : p ≤ d) :
    d ^ p ≤ 162 * 2 ^ d := by
  set x := d + 1 - p with hx
  have hm := Nat.mul_le_mul_left (p - 1) (show 1 ≤ x by omega)
  have hpx : d ≤ p * x := by
    have he : p * x = (p - 1) * x + x := by
      rw [← Nat.add_one_mul]
      congr 1
      omega
    rw [he, Nat.mul_one] at *
    omega
  have hconst : p ^ p * p ! ≤ 162 := by interval_cases p <;> decide
  calc
    d ^ p ≤ (p * x) ^ p := Nat.pow_le_pow_left hpx p
    _ ≤ p ^ p * (p ! * d.choose p) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (pow_le_factorial_choose (n := d) (x := x) (r := p) (by omega))
    _ = (p ^ p * p !) * d.choose p := by rw [mul_assoc]
    _ ≤ 162 * 2 ^ d := Nat.mul_le_mul hconst (Nat.choose_le_two_pow _ _)

private theorem amplified_comparison {m d p e k q f base B : ℕ} (hm : 0 < m)
    (hp : 2 ≤ p) (hp' : p ≤ 3) (hd : p ≤ d) (hq : q + f ≤ d) (hb : 2 ≤ base)
    (hshift : p + e ≤ k * q) (hbase : m ^ k ≤ B * base) :
    (d * m) ^ p * m ^ e * base ^ f ≤ (162 * 2 ^ (q + f) * B ^ q) * base ^ d := by
  have hpow : m ^ (p + e) ≤ (B * base) ^ q :=
    (Nat.pow_le_pow_right hm hshift).trans (by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hbase q)
  have hdq : d - (q + f) + (q + f) = d := by omega
  have hlarge : 2 ^ (d - (q + f)) * base ^ (q + f) ≤ base ^ d := by
    calc
      2 ^ (d - (q + f)) * base ^ (q + f) ≤
          base ^ (d - (q + f)) * base ^ (q + f) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)
      _ = base ^ d := by rw [← pow_add, hdq]
  calc
    (d * m) ^ p * m ^ e * base ^ f = (d ^ p * m ^ (p + e)) * base ^ f := by
      rw [mul_pow, pow_add, mul_assoc (d ^ p)]
    _ ≤ ((162 * 2 ^ d) * (B * base) ^ q) * base ^ f :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (small_power_le_two_pow hp hp' hd) hpow)
    _ = (162 * 2 ^ (q + f) * B ^ q) * (2 ^ (d - (q + f)) * base ^ (q + f)) := by
      have he : 2 ^ d = 2 ^ (d - (q + f)) * 2 ^ (q + f) := by rw [← pow_add, hdq]
      rw [he, mul_pow, pow_add base q f]
      ring
    _ ≤ (162 * 2 ^ (q + f) * B ^ q) * base ^ d := Nat.mul_le_mul_left _ hlarge

/-- A deep turn guarantees a cubic lower bound for the fine path's shuffle count. -/
theorem deep_choose_lower {m a : ℕ} (hm : 20 ≤ m) (ha : 3 ≤ a) (ha' : a + 3 ≤ m - 1) :
    m ^ 3 ≤ 48 * (m - 1).choose a := by
  have hx : m ≤ 2 * (m - 3) := by omega
  have hc := pow_le_factorial_choose (n := m - 1) (r := 3) (x := m - 3) (by omega)
  calc
    m ^ 3 ≤ (2 * (m - 3)) ^ 3 := Nat.pow_le_pow_left hx _
    _ = 8 * (m - 3) ^ 3 := by rw [mul_pow]; rfl
    _ ≤ 8 * (3 ! * (m - 1).choose 3) := Nat.mul_le_mul_left _ hc
    _ = 48 * (m - 1).choose 3 := by rw [← mul_assoc]; rfl
    _ ≤ 48 * (m - 1).choose a :=
      Nat.mul_le_mul_left _ (choose_le_of_sides ha ha')

/-- The large coarse path case with a turn at distance at least three from both ends. -/
theorem interior_estimate {m d a p : ℕ} (hm : 20 ≤ m) (ha : 3 ≤ a) (ha' : a + 3 ≤ m - 1)
    (hp : 2 ≤ p) (hp' : p ≤ 3) (hd : p ≤ d) :
    (d * m) ^ p * (m * (m - 1).choose a) ≤ sharpConstant * (d * (m - 1)).choose (d * a) := by
  let base := (m - 1).choose a
  have hb : 2 ≤ base := by
    have hx : 2 ≤ (4 : ℕ).choose 3 := by decide
    exact hx.trans ((Nat.choose_le_choose 3 (by omega)).trans (choose_le_of_sides ha ha'))
  have he : p + 1 ≤ 3 * (p - 1) := by omega
  have h := amplified_comparison (m := m) (d := d) (p := p) (e := 1) (k := 3)
    (q := p - 1) (f := 1) (base := base) (B := 48) (by omega)
    hp hp' hd (by omega) hb he (deep_choose_lower hm ha ha')
  have hconst : 162 * 2 ^ (p - 1 + 1) * 48 ^ (p - 1) ≤ sharpConstant := by
    interval_cases p <;> decide
  simpa only [pow_one, Nat.mul_assoc] using
    h.trans (Nat.mul_le_mul hconst (choose_pow_le_scaled (m - 1) a d))

/-- The lower shuffle count for a fringe of width (k) at the original scale. -/
theorem fringe_choose_lower {m k : ℕ} (hm : 20 ≤ m) (hk : 2 ≤ k) (hk' : k ≤ 4) :
    m ^ k ≤ 384 * (m - 2).choose k := by
  have hx : m ≤ 2 * (m - 5) := by omega
  have hc := pow_le_factorial_choose (n := m - 2) (r := k) (x := m - 5) (by omega)
  have hconst : 2 ^ k * k ! ≤ 384 := by interval_cases k <;> decide
  calc
    m ^ k ≤ (2 * (m - 5)) ^ k := Nat.pow_le_pow_left hx _
    _ ≤ (2 ^ k * k !) * (m - 2).choose k := by
      rw [mul_pow, mul_assoc]
      exact Nat.mul_le_mul_left _ hc
    _ ≤ 384 * (m - 2).choose k := Nat.mul_le_mul_right _ hconst

/-- The large coarse path case for a fringe of width two through four. -/
theorem fringe_estimate {m d k p : ℕ} (hm : 20 ≤ m) (hk : 2 ≤ k) (hk' : k ≤ 4)
    (hp : 2 ≤ p) (hp' : p ≤ 3) (hd : p ≤ d) :
    (d * m) ^ p * m ^ k ≤ sharpConstant * (d * (m - 2)).choose (d * k) := by
  let base := (m - 2).choose k
  have hb : 2 ≤ base := by
    have hmul : (2 : ℕ) ^ k ≤ (k * 2).choose k := by
      simpa using choose_pow_le_scaled 2 1 k
    have htwo : 2 ≤ (2 : ℕ) ^ k := by
      simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ k by omega)
    exact htwo.trans (hmul.trans (Nat.choose_le_choose k (by omega)))
  have he : p + k ≤ k * p := by interval_cases p <;> omega
  have h := amplified_comparison (m := m) (d := d) (p := p) (e := k) (k := k)
    (q := p) (f := 0) (base := base) (B := 384) (by omega)
    hp hp' hd (by omega) hb he (fringe_choose_lower hm hk hk')
  have hconst : 162 * 2 ^ p * 384 ^ p ≤ sharpConstant := by
    interval_cases p <;> decide
  simpa only [pow_zero, mul_one, Nat.add_zero] using
    h.trans (Nat.mul_le_mul hconst (choose_pow_le_scaled _ _ _))

/-- The linear extension count of a bounded coarse path is at most its factorial.
Even using that bound, the shuffle of two nonempty sides gives adequate decay. -/
theorem small_estimate {m d a p : ℕ} (hm : 3 ≤ m) (hm' : m < 20)
    (ha : 1 ≤ a) (ha' : a + 1 ≤ m - 1)
    (hp : 2 ≤ p) (hp' : p ≤ 3) (hd : p ≤ d) :
    (d * m) ^ p * m ! ≤ sharpConstant * (d * (m - 1)).choose (d * a) := by
  have hmul : 2 ^ d ≤ (d * 2).choose d := by
    simpa using choose_pow_le_scaled 2 1 d
  have hfirst : (d * 2).choose d ≤ (d * (m - 1)).choose d :=
    Nat.choose_le_choose d (Nat.mul_le_mul_left d (by omega))
  have hsecond : (d * (m - 1)).choose d ≤ (d * (m - 1)).choose (d * a) := by
    apply choose_le_of_sides
    · simpa only [mul_one] using Nat.mul_le_mul_left d ha
    · rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left d ha'
  have hresult : 2 ^ d ≤ (d * (m - 1)).choose (d * a) := hmul.trans (hfirst.trans hsecond)
  have hm93 : m ^ p ≤ 19 ^ p := Nat.pow_le_pow_left (by omega) _
  have hmf : m ! ≤ 19 ! := Nat.factorial_le (by omega)
  have hconst : 162 * 19 ^ p * 19 ! ≤ sharpConstant := by interval_cases p <;> decide
  calc
    (d * m) ^ p * m ! = (d ^ p * m ^ p) * m ! := by rw [mul_pow]
    _ ≤ ((162 * 2 ^ d) * 19 ^ p) * 19 ! :=
      Nat.mul_le_mul (Nat.mul_le_mul (small_power_le_two_pow hp hp' hd) hm93) hmf
    _ = (162 * 19 ^ p * 19 !) * 2 ^ d := by ring
    _ ≤ sharpConstant * (d * (m - 1)).choose (d * a) := Nat.mul_le_mul hconst hresult

/-- The endpoint coarse path has an exact quotient after inflation. -/
theorem endpoint_choose_eq {m d : ℕ} (hm : 2 ≤ m) (hd : 0 < d) :
    (d * (m - 1)).choose d = (m - 1) * (d * (m - 1) - 1).choose (d - 1) := by
  let M := d * (m - 1)
  have hM : 0 < M := Nat.mul_pos hd (by omega)
  have hM' : M - 1 + 1 = M := by omega
  have hd' : d - 1 + 1 = d := by omega
  have he := Nat.add_one_mul_choose_eq (M - 1) (d - 1)
  rw [hM', hd'] at he
  change M.choose d = _
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [mul_comm d (M.choose d), ← he]
  change ((d * (m - 1)) * _) = _
  rw [mul_assoc]

/-- For divisor two, the exact endpoint quotient is the larger size minus three. -/
theorem endpoint_two {m : ℕ} (hm : 2 ≤ m) :
    (2 * m - 3) * (m - 1) = (2 * (m - 1)).choose 2 := by
  rw [endpoint_choose_eq hm (by decide), Nat.choose_one_right]
  have he : 2 * (m - 1) - 1 = 2*m - 3 := by omega
  rw [he, mul_comm]

/-- The endpoint quotient provides a quadratic bound for d = 3
and a cubic bound for d ≥ 4. -/
theorem endpoint_estimate {m d p : ℕ} (hm : 20 ≤ m)
    (hp : 2 ≤ p) (hp' : p ≤ 3) (hd : p + 1 ≤ d) :
    (d * m) ^ p * (m - 1) ≤ sharpConstant * (d * (m - 1)).choose d := by
  let n := d * m
  let M := d * (m - 1) - 1
  have hdm : d * (m - 1) + d = n := by
    unfold n
    rw [← Nat.mul_succ]
    congr 1
    omega
  have hnd : 8 * d ≤ n := by
    change 8 * d ≤ d * m
    rw [Nat.mul_comm 8 d]
    exact Nat.mul_le_mul_left d (by omega)
  have hsides : M.choose p ≤ M.choose (d - 1) := by
    apply choose_le_of_sides
    · omega
    · dsimp only [M]
      omega
  have hhalf : n ≤ 2 * (M + 1 - p) := by
    dsimp only [M]
    omega
  have hsmall := pow_le_factorial_choose (n := M) (r := p) (x := M + 1 - p) (by
    dsimp only [M]
    omega)
  have hconst : 2 ^ p * p ! ≤ sharpConstant := by interval_cases p <;> decide
  have hpow : n ^ p ≤ sharpConstant * M.choose (d - 1) := calc
    n ^ p ≤ (2 * (M + 1 - p)) ^ p := Nat.pow_le_pow_left hhalf _
    _ ≤ (2 ^ p * p !) * M.choose p := by
      rw [mul_pow, mul_assoc]
      exact Nat.mul_le_mul_left _ hsmall
    _ ≤ sharpConstant * M.choose (d - 1) := Nat.mul_le_mul hconst hsides
  rw [endpoint_choose_eq (by omega) (by omega)]
  change n ^ p * (m - 1) ≤ sharpConstant * ((m - 1) * M.choose (d - 1))
  exact (Nat.mul_le_mul_right _ hpow).trans_eq (by ring)

/-- Multiply a numerical comparison by the shared number of side-extension choices. -/
theorem transfer_comparison {factor coarseShuffle fineShuffle coarse fine sideCount : ℕ}
    (h : factor * coarseShuffle ≤ sharpConstant * fineShuffle)
    (hcoarse : coarse ≤ coarseShuffle * sideCount)
    (hfine : fineShuffle * sideCount ≤ fine) :
    factor * coarse ≤ sharpConstant * fine := by
  calc
    factor * coarse ≤ factor * (coarseShuffle * sideCount) := Nat.mul_le_mul_left _ hcoarse
    _ = (factor * coarseShuffle) * sideCount := by rw [mul_assoc]
    _ ≤ (sharpConstant * fineShuffle) * sideCount := Nat.mul_le_mul_right _ h
    _ = sharpConstant * (fineShuffle * sideCount) := by rw [mul_assoc]
    _ ≤ sharpConstant * fine := Nat.mul_le_mul_left _ hfine

/-- A uniform quadratic comparison eventually implies the requisite linear comparison. -/
theorem linear_of_quadratic {n coarse fine : ℕ} (hn : sharpConstant ≤ n)
    (h : n ^ 2 * coarse ≤ sharpConstant * fine) :
    (n - 3) * coarse ≤ fine := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < sharpConstant by decide)
  calc
    sharpConstant * ((n - 3) * coarse) = (sharpConstant * (n - 3)) * coarse := by rw [mul_assoc]
    _ ≤ n ^ 2 * coarse := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hn (Nat.sub_le _ _))
    _ ≤ sharpConstant * fine := h

/-- Extract the fine count's cubic lower bound from a deep turn. -/
theorem fine_deep_estimate {n a fine : ℕ} (hn : 20 ≤ n) (ha : 3 ≤ a) (ha' : a + 3 ≤ n - 1)
    (hfine : (n - 1).choose a ≤ fine) : n ^ 3 ≤ sharpConstant * fine :=
  (deep_choose_lower hn ha ha').trans (Nat.mul_le_mul (by decide) hfine)

/-- Extract the fine count's quadratic lower bound from a fringe of width at least two. -/
theorem fine_fringe_estimate {n k fine : ℕ} (hn : 20 ≤ n) (hk : 2 ≤ k) (hk' : k ≤ 4)
    (hfine : (n - 2).choose k ≤ fine) : n ^ 2 ≤ sharpConstant * fine :=
  (Nat.pow_le_pow_right (by omega) hk).trans
    ((fringe_choose_lower hn hk hk').trans (Nat.mul_le_mul (by decide) hfine))

#print axioms interior_estimate
#print axioms fringe_estimate
#print axioms small_estimate
#print axioms endpoint_two
#print axioms endpoint_estimate
#print axioms linear_of_quadratic
#print axioms fine_deep_estimate
#print axioms fine_fringe_estimate

end KiwiLean.Wave50_8SharpEstimates
