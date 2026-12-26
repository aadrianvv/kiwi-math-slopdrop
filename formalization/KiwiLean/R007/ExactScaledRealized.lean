import KiwiLean.R007.ExactRealizedBoxLower
import KiwiLean.R007.ExactQuarterSplitLimit

/-! The two low arrays each pay one stationary power. The remaining
conditional probability pays only the two exact-size prices. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT Temperature PartitionSmooth
open scoped ENNReal Topology

theorem central_quarter_le {M : ℝ} (big : 100 ≤ M) {d : ℕ} (locate : |loc M d| ≤ 1) :
    quarterSide M ≤ d := by
  have mp : 0 < M := by linarith
  have sp := Real.sqrt_pos.mpr mp
  rw [loc,abs_div,abs_of_pos sp,div_le_iff₀ sp,one_mul] at locate
  have gap : sqrt M < 1/8*M := by
    nlinarith only [big,Real.sq_sqrt mp.le,sq_nonneg (M-100)]
  have cent := (central_side_half_to_one mp d (le_refl (1/8:ℝ)) (locate.trans_lt gap)).1
  have l : (quarterSide M : ℝ) ≤ M / 4 := Nat.floor_le (by positivity)
  exact_mod_cast (show (quarterSide M : ℝ) ≤ d by linarith)

theorem scaled_realized_lower (n L u v : ℕ) (lp : 0 < L)
    (B : Set EarlyWingMark) (bm : MeasurableSet B) {p a θ : ℝ} (hp : 0 < p) (ap : 0 < a)
    (early : a ≤ (temperature n)^θ * (earlyLaw (originalTilt n) lp).real B)
    (late : ∀ x y : ArrayPair L, earlyTriple lp (x.1,y.1) ∈ B → earlyTriple lp (y.2,x.2) ∈ B →
      p ≤ (originalScale n)^2 * ((tailPairLaw (originalTilt n) L u).prod
        (tailPairLaw (originalTilt n) L v)).real (late5Event n L (earlyFive lp x y))) :
    p * a^2 ≤ trueScaledPair θ n (L+u) (L+v) := by
  have sp := sq_pos_of_pos (scale_pos_of_integer n)
  have bound := realized_box_lower (originalTilt n) n L u v lp B bm (div_pos hp sp).le
    (fun x y hx hy => (div_le_iff₀' sp).mpr (late x y hx hy))
  let M := temperature n
  let S := (originalScale n)^2
  let b₀ := (earlyLaw (originalTilt n) lp).real B
  have eq : M^(2*θ) = (M^θ)^2 := by rw [pow_two, ← rpow_add (temperature_pos n)]; congr 1; ring
  have nn := mul_nonneg (sq_nonneg (M^θ)) sp.le
  unfold trueScaledPair twoSideScale
  rw [eq]
  calc
    _ ≤ p * (M^θ*b₀)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap.le early _) hp.le
    _ = (M^θ)^2*S*(p/S*b₀^2) := by field_simp [show S ≠ 0 from sp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left bound nn

#print axioms scaled_realized_lower
end KiwiLean.R007.BlockFourier.MacroBridge
