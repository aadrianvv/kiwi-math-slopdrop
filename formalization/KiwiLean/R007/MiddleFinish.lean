import KiwiLean.R007.MiddleReserve

/-! # A common exact completion price for either side of a comparison -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Middle
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {m w n : ℕ} {R Q : ℝ}

def window := 1+3*tolerance + 2*prefixMomentConstant 2/tol
def reachCost (Q : ℝ) := 2*((1+Q)*prefixMomentConstant 2)/tol

theorem window_large : 1+3*tolerance ≤ window := by
  have := tol_pos
  unfold window prefixMomentConstant
  exact le_add_of_nonneg_right (by positivity)

theorem window_one : 1 ≤ window := by linarith [window_large,tolerance_pos]
theorem window_pos : 0 < window := zero_lt_one.trans_le window_one
theorem reachCost_pos (hq : 1 ≤ Q) : 0 < reachCost Q := by
  have := tol_pos
  have : 0 < Q := zero_lt_one.trans_le hq
  unfold reachCost prefixMomentConstant
  positivity

theorem window_tail (n : ℕ) (hm : 0 < m) :
    (pairLaw (originalTilt n) m).real (typical (temperature_pos n) m window)ᶜ ≤ tol := by
  apply (atypical_price _ hm window_pos (le_refl 2) (by decide)).trans
  rw [←mul_div_assoc,div_le_iff₀ (pow_pos window_pos _)]
  have he : 2*prefixMomentConstant 2/tol ≤ window := by
    unfold window
    linarith [tolerance_pos]
  have hw : window ≤ window^2 := by nlinarith [window_one]
  linarith only [(div_le_iff₀ tol_pos).mp he,mul_le_mul_of_nonneg_left hw tol_pos.le]

theorem reach_tail (n : ℕ) (hq : 1 ≤ Q) (hm : 0 < m) (hw : 0 < w)
    (hu : (w:ℝ) ≤ Q*m) :
    2*(tailWingLaw (originalTilt n) m w).real
      (calm (temperature_pos n) m w (reachCost Q))ᶜ ≤ tol := by
  apply (mul_le_mul_of_nonneg_left (calm_price _ m hw (reachCost_pos hq))
    (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [←mul_div_assoc,div_le_iff₀ (reachCost_pos hq),reachCost,mul_div_cancel₀ _ tol_pos.ne']
  have hi : (w:ℝ)/m ≤ Q := (div_le_iff₀ (by positivity)).mpr hu
  have hp : 0 < prefixMomentConstant 2 := by unfold prefixMomentConstant; positivity
  gcongr

def finished (n : ℕ) (Q : ℝ) (u : ArrayPair m) (w : ℕ) :=
  {v | v ∈ finishes n u w ∧ v.1 ∈ calm (temperature_pos n) m w (reachCost Q) ∧
    v.2 ∈ calm (temperature_pos n) m w (reachCost Q)}

set_option maxHeartbeats 600000 in
theorem finish_price :
    ∀ᶠ n : ℕ in atTop, ∀ {m w : ℕ}, 0 < m → (m:ℝ) ≤ Rate.available n →
      window*√(m:ℝ) ≤ tol*√(temperature n) →
      reservePrice ≤ fibreWeight n (m+w) → ∀ {Q : ℝ}, 1 ≤ Q → (w:ℝ) ≤ Q*m →
      ∀ u : ArrayPair m, |net (temperature n) u| ≤ window*√(m:ℝ) →
      (pairLaw (originalTilt n) (m+w)).real (sizeFiber n (m+w)) / 4 ≤
        (tailPairLaw (originalTilt n) m w).real (finished n Q u w) := by
  filter_upwards [side_large,stock_cover,stock_large.eventually net_price,
    stock_large.eventually (eventually_gt_atTop (0:ℕ))] with n hs hc ht hp
  intro m w hm hm' hr hd Q hq hw u hu
  have hl := (hs _ hd).1
  have hfit := stock_fit hm'
  have hf : m+2*stock n ≤ m+w := by exact_mod_cast hfit.trans hl.le
  have ht' : ((m+2*stock n:ℕ):ℝ) ≤ temperature n :=
    hfit.trans (mul_le_of_le_one_left (temperature_pos _).le cut_le_one)
  have hw' : 2*stock n ≤ w := by omega
  have hnet := ht (temperature_pos n) hm hw' ht' window_pos n u
    (hu.trans (by linarith [mul_nonneg window_pos.le (sqrt_nonneg (m:ℝ))]))
  have hcost := tail_cost (temperature_pos n) hp hw' ht' n u
    (calm (temperature_pos n) m w (reachCost Q))
  have hl1 := smooth_loss hc hr
  have hl2 := charge_loss hc (window_tail n hm)
  have hl3 := charge_loss hc (reach_tail n hq hm (by omega) hw)
  unfold fibreWeight at hd
  unfold originalTilt at hd hl2 hl3 ⊢
  unfold finished
  apply le_of_mul_le_mul_left _ (scale_pos_of_integer n)
  nlinarith only [hd,hl1,hl2,hl3,
    mul_le_mul_of_nonneg_left hnet (scale_pos_of_integer n).le,
    mul_le_mul_of_nonneg_left hcost (scale_pos_of_integer n).le]

#print axioms finish_price
end KiwiLean.R007.Switch.Low.Middle
