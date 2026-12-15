module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fixed-count Goldberg: exact localization of the stationarity root

FIXED-COUNTS.md §2, equations (3)–(4), after the three-active-mark
identity for H.  This argument works directly with the fixed-point
equation. It does not assume Schiffer feasibility, prove that a
minimizer yields the stationarity equation, or use Rouché.
-/

namespace KiwiLean.R400.FixedCriticalLocalization

noncomputable section

/-- The three active marks in the unit-normalized configuration. -/
structure UnitMarks where
  a : ℂ
  b : ℂ
  c : ℂ
  normA : ‖a‖ = 1
  normB : ‖b‖ = 1
  normC : ‖c‖ = 1

def UnitMarks.centerSum (m : UnitMarks) : ℂ := m.a + m.b + m.c

def UnitMarks.cubic (m : UnitMarks) (z : ℂ) : ℂ :=
  (z-m.a) * (z-m.b) * (z-m.c)

def scaledArgument (R : ℝ) (z : ℂ) : ℂ := z / ((R : ℂ)^2)

def epsilon (m : UnitMarks) (R : ℝ) (z : ℂ) : ℂ :=
  ((R : ℂ)^4)⁻¹ * ((scaledArgument R z - m.centerSum) / m.cubic (scaledArgument R z))

def correctionMap (m : UnitMarks) (R : ℝ) (z : ℂ) : ℂ :=
  m.centerSum + epsilon m R z * m.cubic z

/-- Q from (3) after substituting H(s) = −(s−S)/P(s).  At a pole,
the total division is not a meromorphic evaluation; the comparison
theorems explicitly exclude marks where they evaluate Q. -/
def stationarityQ (m : UnitMarks) (R : ℝ) (z : ℂ) : ℂ :=
  -(z-m.centerSum) / m.cubic z + epsilon m R z

theorem norm_scale {R : ℝ} (rNonneg : 0 ≤ R) (z : ℂ) :
    ‖scaledArgument R z‖ = ‖z‖ / R^2 := by
  rw [scaledArgument, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg rNonneg]

theorem norm_scale_le {R : ℝ} (radius : 39 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖scaledArgument R z‖ ≤ 1/39 := by
  have pos : 0 < R := by linarith
  rw [norm_scale pos.le]
  calc
    ‖z‖ / R^2 ≤ R / R^2 := (div_le_div_iff_of_pos_right (by positivity)).2 hz
    _ = 1 / R := by field_simp [pos.ne']
    _ ≤ 1 / 39 := one_div_le_one_div_of_le (by norm_num) radius

private theorem norm_sub_unit_lower {z a : ℂ} (ha : ‖a‖ = 1) :
    1 - ‖z‖ ≤ ‖z-a‖ := by
  have bound := norm_add_le (a-z) z
  rw [sub_add_cancel, ha, norm_sub_rev a z] at bound
  linarith

theorem cubic_norm_upper (m : UnitMarks) (z : ℂ) :
    ‖m.cubic z‖ ≤ (‖z‖+1)^3 := by
  have a : ‖z-m.a‖ ≤ ‖z‖+1 := by simpa only [m.normA] using norm_sub_le z m.a
  have b : ‖z-m.b‖ ≤ ‖z‖+1 := by simpa only [m.normB] using norm_sub_le z m.b
  have c : ‖z-m.c‖ ≤ ‖z‖+1 := by simpa only [m.normC] using norm_sub_le z m.c
  rw [UnitMarks.cubic, norm_mul, norm_mul, pow_succ, pow_two]
  gcongr

theorem cubic_norm_lower (m : UnitMarks) {z : ℂ} (near : ‖z‖ ≤ 1/39) :
    9/10 ≤ ‖m.cubic z‖ := by
  have a : 38/39 ≤ ‖z-m.a‖ := (by linarith : 38/39 ≤ 1-‖z‖).trans
    (norm_sub_unit_lower m.normA)
  have b : 38/39 ≤ ‖z-m.b‖ := (by linarith : 38/39 ≤ 1-‖z‖).trans
    (norm_sub_unit_lower m.normB)
  have c : 38/39 ≤ ‖z-m.c‖ := (by linarith : 38/39 ≤ 1-‖z‖).trans
    (norm_sub_unit_lower m.normC)
  rw [UnitMarks.cubic, norm_mul, norm_mul]
  calc
    9/10 ≤ (38/39 : ℝ) * (38/39) * (38/39) := by norm_num
    _ ≤ _ := by gcongr

theorem cubic_ne_zero_in_unit (m : UnitMarks) {z : ℂ} (hz : ‖z‖ < 1) :
    m.cubic z ≠ 0 := by
  apply norm_pos_iff.mp
  rw [UnitMarks.cubic, norm_mul, norm_mul]
  exact mul_pos (mul_pos
    ((sub_pos.mpr hz).trans_le (norm_sub_unit_lower m.normA))
    ((sub_pos.mpr hz).trans_le (norm_sub_unit_lower m.normB)))
    ((sub_pos.mpr hz).trans_le (norm_sub_unit_lower m.normC))

theorem epsilon_norm_le (m : UnitMarks) (sumBound : ‖m.centerSum‖ ≤ 1)
    {R : ℝ} (radius : 39 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖epsilon m R z‖ ≤ 2 / R^4 := by
  have pos : 0 < R := by linarith
  have near := norm_scale_le radius hz
  have lower := cubic_norm_lower m near
  have lowerPos : 0 < ‖m.cubic (scaledArgument R z)‖ := by linarith
  have num : ‖scaledArgument R z - m.centerSum‖ ≤ 11/10 := by
    have tri := norm_sub_le (scaledArgument R z) m.centerSum
    linarith
  have quotient : ‖scaledArgument R z - m.centerSum‖ / ‖m.cubic (scaledArgument R z)‖ ≤ 2 := by
    apply (div_le_iff₀ lowerPos).2
    linarith
  rw [epsilon, norm_mul, norm_div, norm_inv, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos]
  calc
    _ ≤ (R^4)⁻¹ * 2 := mul_le_mul_of_nonneg_left quotient (by positivity)
    _ = _ := by ring

theorem epsilon_norm_lt_one_millionth (m : UnitMarks) (sumBound : ‖m.centerSum‖ ≤ 1)
    {R : ℝ} (radius : 39 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖epsilon m R z‖ < 1/1000000 := by
  have p : 0 < R^4 := by positivity
  have four : (39:ℝ)^4 ≤ R^4 := pow_le_pow_left₀ (by norm_num) radius 4
  apply (epsilon_norm_le m sumBound radius hz).trans_lt
  apply (div_lt_iff₀ p).2
  norm_num at four ⊢
  linarith

theorem stationarityQ_mul_cubic (m : UnitMarks) (R : ℝ) {z : ℂ}
    (noPole : m.cubic z ≠ 0) :
    stationarityQ m R z * m.cubic z = correctionMap m R z - z := by
  rw [stationarityQ, correctionMap, add_mul, div_mul_cancel₀ _ noPole]
  ring

theorem stationarityQ_zero_iff_fixed (m : UnitMarks) (R : ℝ) {z : ℂ}
    (noPole : m.cubic z ≠ 0) :
    stationarityQ m R z = 0 ↔ correctionMap m R z = z := by
  rw [← sub_eq_zero (a := correctionMap m R z) (b := z), ← stationarityQ_mul_cubic m R noPole,
    mul_eq_zero, or_iff_left noPole]

/-- Any fixed point in the full large disk already lies in |z|<2.
The cubic growth is absorbed by R⁻⁴ even up to |z|=R. -/
theorem fixedPoint_norm_lt_two (m : UnitMarks) (sumBound : ‖m.centerSum‖ ≤ 1)
    {R : ℝ} (radius : 39 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R)
    (fixed : correctionMap m R z = z) : ‖z‖ < 2 := by
  by_contra! large
  let r := ‖z‖
  have rpos : 0 < r := by dsimp [r]; linarith
  have Rpos : 0 < R := by linarith
  have fixedEq : z - m.centerSum = epsilon m R z * m.cubic z := by
    rw [correctionMap] at fixed
    linear_combination -fixed
  have base : r - 1 ≤ ‖z-m.centerSum‖ := by
    have bound := norm_add_le (z-m.centerSum) m.centerSum
    rw [sub_add_cancel] at bound
    dsimp [r]
    linarith
  have normP : ‖m.cubic z‖ ≤ (3*r/2)^3 :=
    (cubic_norm_upper m z).trans
      (pow_le_pow_left₀ (by positivity) (by dsimp [r]; linarith) 3)
  have eCap := epsilon_norm_le m sumBound radius hz
  have initial : r/2 ≤ (2/R^4) * (3*r/2)^3 := by
    calc
      r/2 ≤ r-1 := by dsimp [r]; linarith
      _ ≤ ‖z-m.centerSum‖ := base
      _ = ‖epsilon m R z‖ * ‖m.cubic z‖ := by rw [fixedEq, norm_mul]
      _ ≤ _ := by gcongr
  rw [div_mul_eq_mul_div] at initial
  have cleared := (le_div_iff₀ (by positivity : 0 < R^4)).1 initial
  have cancelOne : r * (R^4/2) ≤ r * ((27/4)*r^2) := by
    calc
      _ = (r/2)*R^4 := by ring
      _ ≤ 2*(3*r/2)^3 := cleared
      _ = _ := by ring
  have ratio : R^4/2 ≤ (27/4)*R^2 :=
    (le_of_mul_le_mul_left cancelOne rpos).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rpos.le hz 2) (by norm_num))
  have cancelTwo : R^2 * (R^2/2) ≤ R^2 * (27/4) := by
    calc
      _ = R^4/2 := by ring
      _ ≤ _ := by simpa only [mul_comm (R^2)] using ratio
  have impossible := le_of_mul_le_mul_left cancelTwo (by positivity : 0 < R^2)
  have sq : (39:ℝ)^2 ≤ R^2 := pow_le_pow_left₀ (by norm_num) radius 2
  linarith

/-- Original equation (4), with a strict correction size, once the
stationarity Q vanishes at a nonmark. -/
theorem stationarity_localization (m : UnitMarks) (sumBound : ‖m.centerSum‖ ≤ 1)
    {R : ℝ} (radius : 39 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) (noPole : m.cubic z ≠ 0)
    (zero : stationarityQ m R z = 0) :
    ‖z‖ < 2 ∧ z - m.centerSum = epsilon m R z * m.cubic z ∧
      ‖epsilon m R z‖ < 1/1000000 := by
  have fixed := (stationarityQ_zero_iff_fixed m R noPole).1 zero
  refine ⟨fixedPoint_norm_lt_two m sumBound radius hz fixed, ?_,
    epsilon_norm_lt_one_millionth m sumBound radius hz⟩
  rw [correctionMap] at fixed
  linear_combination -fixed

end
end KiwiLean.R400.FixedCriticalLocalization
