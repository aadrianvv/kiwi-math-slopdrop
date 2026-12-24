module

public import KiwiLean.P5a.UnitRadius

/-! # The loss pays for changing the correction coefficients

Round the coefficient up when the correction is positive and down
otherwise. The rounded linear statistic is then an upper bound, and
its quadratic error has bounded average by the mean-density hypothesis. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Real Finset
open scoped BigOperators

set_option maxHeartbeats 600000

variable {m : ℕ} {ρ V C : ℝ} {D F : ClockTree}

noncomputable def changeBound (V C : ℝ) :=
  1 + (6272*V + 896) * unitConstant C

theorem changeBound_pos (hV : 0 ≤ V) (hC : 0 ≤ C) : 0 < changeBound V C := by
  have hh := unitConstant_pos hC
  unfold changeBound
  positivity

private theorem round_direction (hr : 0 < ρ) (x y : ℝ) :
    ∃ a : ℤ, x*y ≤ ((a:ℝ)/ρ)*y ∧ |(a:ℝ)/ρ - x| ≤ 1/ρ := by
  by_cases hy : 0 ≤ y
  · refine ⟨-⌊-(x*ρ)⌋,?_⟩
    rw [Int.cast_neg]
    have h₁ := Int.floor_le (-(x*ρ))
    have h₂ := Int.lt_floor_add_one (-(x*ρ))
    refine ⟨mul_le_mul_of_nonneg_right ((le_div_iff₀ hr).mpr (by linarith)) hy,?_⟩
    rw [div_sub' hr.ne',abs_div,abs_of_pos hr,div_le_div_iff_of_pos_right hr,abs_le]
    constructor <;> linarith only [h₁,h₂]
  · refine ⟨⌊x*ρ⌋,?_⟩
    have h₁ := Int.floor_le (x*ρ)
    have h₂ := Int.lt_floor_add_one (x*ρ)
    refine ⟨mul_le_mul_of_nonpos_right ((div_le_iff₀ hr).mpr h₁) (le_of_not_ge hy),?_⟩
    rw [div_sub' hr.ne',abs_div,abs_of_pos hr,div_le_div_iff_of_pos_right hr,abs_le]
    constructor <;> linarith only [h₁,h₂]

private theorem change_pointwise {x y a : ℝ} (hρ : 1 ≤ ρ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : |a - (clockWeight ρ x - clockWeight ρ y)| ≤ 1/ρ) :
    |a| ≤ 2 ∧ a^2 * x ≤ 4 * clockLoss ρ x y + (2/ρ^2) * x := by
  have hr := zero_lt_one.trans_le hρ
  have h₁ := clockWeight_bounds hr hx
  have h₂ := clockWeight_bounds hr hy
  have hb : 1/ρ ≤ 1 := (div_le_one hr).mpr hρ
  refine ⟨abs_le.mpr (by constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,
    (abs_le.mp ha).1,(abs_le.mp ha).2,hb]),?_⟩
  let u := clockWeight ρ x - clockWeight ρ y
  have hs := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs,div_pow,one_pow] at hs
  have h₃ : a^2 ≤ 2*u^2 + 2/ρ^2 := by
    change (a-u)^2 ≤ _ at hs
    rw [show (2:ℝ)/ρ^2 = 2*(1/ρ^2) by ring]
    linarith only [hs,sq_nonneg (a-2*u)]
  have h₄ : x*u^2 ≤ 2*clockLoss ρ x y := clockWeight_variance hr hx hy
  linarith only [mul_le_mul_of_nonneg_right h₃ hx,h₄]

private theorem change_arith {E Z L K : ℝ} (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hl : L ≤ K) (hk : 1 ≤ K) (hZ : Z ≤ 4*E+2) :
    56 * (√(V * Z * (unitConstant C * L)) + 16*(unitConstant C * L)) ≤
      E/2 + changeBound V C * K := by
  let R := unitConstant C * L
  have hu := unitConstant_pos hC
  have hr : 0 ≤ R := mul_nonneg hu.le hL
  have hs : √(V*Z*R) ≤ √(4*E+2)*√(V*R) := by
    rw [← sqrt_mul (by positivity : 0 ≤ 4*E+2)]
    apply sqrt_le_sqrt
    linarith only [mul_le_mul_of_nonneg_right hZ (mul_nonneg hV hr)]
  have hh : 56 * (√(4*E+2)*√(V*R) + 16*R) ≤ E/2 + 1/4 + (6272*V + 896)*R := by
    have h := sq_nonneg (√(4*E+2) - 224*√(V*R))
    rw [sub_sq,mul_pow,sq_sqrt (by positivity : 0 ≤ 4*E+2),sq_sqrt (mul_nonneg hV hr)] at h
    linarith only [h]
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hu.le)
    (by positivity : 0 ≤ 6272*V+896)
  unfold R at hs hh
  unfold changeBound
  linarith only [hs,hh,h₁,hk]

private theorem expected_cost (x y f : ClockNode m → ℝ)
    (hρ : 1 ≤ ρ) (hx : ∀ p, 0 ≤ x p) (hy : ∀ p, 0 ≤ y p)
    (hmean : (𝔼 p, x p) ≤ ρ) :
    ∃ a : ClockNode m → ℤ, (∀ p, |coeff ρ a p| ≤ 2) ∧
      (𝔼 p, (clockWeight ρ (x p) - clockWeight ρ (y p))*f p) ≤
        (𝔼 p, coeff ρ a p * f p) ∧
      (𝔼 p, (coeff ρ a p)^2 * x p) ≤ 4*(𝔼 p, clockLoss ρ (x p) (y p)) + 2 := by
  let b := fun p => clockWeight ρ (x p) - clockWeight ρ (y p)
  have hr := zero_lt_one.trans_le hρ
  have hh (p) : ∃ a : ℤ, b p*f p ≤ (a:ℝ)/ρ*f p ∧ |(a:ℝ)/ρ - b p| ≤ 1/ρ :=
    round_direction hr (b p) (f p)
  let a := fun p => Classical.choose (hh p)
  have ha (p) : b p*f p ≤ coeff ρ a p*f p ∧ |coeff ρ a p - b p| ≤ 1/ρ :=
    Classical.choose_spec (hh p)
  have hp (p) := change_pointwise hρ (hx p) (hy p) (ha p).2
  refine ⟨a,fun p => (hp p).1,expect_le_expect (fun p _ => (ha p).1),?_⟩
  refine (expect_le_expect (s := univ) (fun p _ => (hp p).2)).trans ?_
  rw [expect_add_distrib,← mul_expect,← mul_expect]
  have ht := mul_le_mul_of_nonneg_left hmean (by positivity : 0 ≤ 2/ρ^2)
  have hu : 2/ρ^2*ρ ≤ 2 := by field_simp; linarith
  exact add_le_add_right (ht.trans hu) _

theorem UnitEstimate.weight_change (h : UnitEstimate ρ V C (D (m+1)) (F (m+1)))
    (hV : 0 ≤ V) (hC : 0 ≤ C) (hρ : 1 ≤ ρ) (hL : 1 ≤ log (2*ρ))
    (hl : log (2*ρ) ≤ ρ^(1/3:ℝ)) (hD : ∀ j p, 0 ≤ D j p)
    (hmean : ∀ j, (𝔼 p, D j p) ≤ ρ) :
    weightChange ρ D F m ≤ levelLoss ρ D (m+1)/2 + changeBound V C * ρ^(1/3:ℝ) := by
  obtain ⟨a,ha,hh,hs⟩ := expected_cost (D (m+1)) (fun p => D m (clockParent p)) (F (m+1))
    hρ (hD _) (fun p => hD _ (clockParent p)) (hmean _)
  have hE := (levelLoss_bounds (zero_lt_one.trans_le hρ) hD hmean m).1
  rw [levelLoss] at hE
  rw [weightChange,levelLoss]
  refine (hh.trans (le_abs_self _)).trans ((h a ha).trans ?_)
  exact change_arith hE hV hC (zero_le_one.trans hL) hl (hL.trans hl) hs

end KiwiLean.P5a.SparseReplay
