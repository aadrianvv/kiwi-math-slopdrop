import KiwiLean.R007.ExactTrueLowBoxCompact
import KiwiLean.R007.ExactQuarterSplitLimit
import KiwiLean.R007.OrdinaryCanonicalGibbsOrder
import KiwiLean.R007.OrdinaryRelativeTerminalMark

/-! On a fixed compact set of low charges the true nonnegative-cut
event still has its full order. The terminal contrast and total-area
estimates control the two individual charges without independence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT Temperature Gaussian
open scoped ENNReal Topology

theorem stationary_quarter_low_box {θ D : ℝ} (tp : 0 ≤ θ) (dp : 0 < D)
    (stat : StationaryPrefactor θ D) :
    ∃ R : ℝ, 0 < R ∧ ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      ∀ lp : 0 < quarterSide (temperature n), a ≤ (temperature n)^θ *
        (earlyLaw (originalTilt n) lp).real
          (lowWingBox (temperature_pos n) (quarterSide (temperature n)) R) := by
  obtain ⟨geo,large,small⟩ := quarter_split_asymptotic temperature temperature_pos temperature_large
  obtain ⟨X,xp,N,tail⟩ := original_cut_terminal_relative (show 0 < (1/4:ℝ) by norm_num)
  have tight : EarlyTerminalTight temperature temperature_pos (fun n => quarterSide (temperature n)) := by
    refine ⟨X,xp,?_⟩
    filter_upwards [large.eventually_ge_atTop N,small] with n hn smalln
    exact tail hn (temperature_pos n) (by linarith)
  obtain ⟨c,_,cp,_,L,order⟩ := ordinary_at_stationary_exponent dp stat
  apply scaled_genuine_low_box temperature (fun n => quarterSide (temperature n)) temperature_pos
    temperature_large (by norm_num : 0 < (1/4:ℝ)) tp geo small tight cp
  filter_upwards [large.eventually_ge_atTop L,small] with n hn smalln
  exact (order hn (temperature_pos n) (by linarith)).1

#print axioms stationary_quarter_low_box
end KiwiLean.R007.BlockFourier.MacroBridge
