import KiwiLean.R007.ExactDampedMass
import KiwiLean.R007.ExactCanonicalPairedUpper

/-! The weighted three-coordinate laws have bounded mass and uniformly
small negative-slope tails. The only input here is the stationary
one-wing gate, without any joint limit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT Temperature
open scoped ENNReal NNReal Topology

def quarterBase (θ : ℝ) (n : ℕ) : Measure (QuarterPair n) :=
  ENNReal.ofReal ((temperature n)^θ) • pairLaw (originalTilt n) (quarterSide (temperature n))

theorem quarter_weighted_apply (θ : ℝ) (n : ℕ) {S : Set LowTriple} (ms : MeasurableSet S) :
    (weightedQuarterLaw θ n).toMeasure S =
      ∫⁻ x in quarterTriple n ⁻¹' S, ENNReal.ofReal (slopeDamping (quarterTriple n x).1)
        ∂quarterBase θ n := by
  rw [weightedQuarterLaw,FiniteMeasure.toMeasure_map,Measure.map_apply (measurable_of_countable _) ms]
  let μ := pairLaw (originalTilt n) (quarterSide (temperature n))
  change (μ.withDensity (quarterDensity θ n)) _ = _
  rw [withDensity_apply _ ((measurable_of_countable _) ms),quarterBase,Measure.restrict_smul,
    lintegral_smul_measure,smul_eq_mul,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  exact ENNReal.ofReal_mul (rpow_nonneg (temperature_pos n).le _)

theorem quarter_base_cap {θ D : ℝ} (tp : 0 ≤ θ) (dp : 0 < D)
    (stat : StationaryPrefactor θ D) :
    ∃ (A : ℝ≥0∞) (k : ℕ), A ≠ ∞ ∧ ∀ᶠ n in atTop, ∀ j : ℕ,
      quarterBase θ n {x | -(j:ℝ) ≤ (quarterTriple n x).1} ≤ A*ENNReal.ofReal ((1+(j:ℝ))^k) := by
  obtain ⟨C,cp,k,L,gate⟩ := Gaussian.true_low_slope_at_stationary dp stat
  obtain ⟨_,large,small⟩ := quarter_split_asymptotic temperature temperature_pos temperature_large
  refine ⟨ENNReal.ofReal ((4:ℝ)^θ*C),k,ENNReal.ofReal_ne_top,?_⟩
  filter_upwards [large.eventually_ge_atTop L,large.eventually_gt_atTop 0,small] with n ok lp lim j
  let M := temperature n
  let m := quarterSide M
  have mp := temperature_pos n
  have le : (m:ℝ) ≤ M := by dsimp [m,M]; linarith
  have geo : M/4 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have factor : M^θ ≤ (4:ℝ)^θ * ((m:ℝ)+1)^θ := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity : 0 ≤ (m:ℝ)+1)]
    exact Real.rpow_le_rpow mp.le (by linarith) tp
  let E := {x : QuarterPair n | -(j:ℝ) ≤ (quarterTriple n x).1}
  let μ := pairLaw (originalTilt n) m
  have H : ((m:ℝ)+1)^θ * μ.real E ≤ C * (1+(j:ℝ))^k := by
    simp only [E,quarterTriple,dite_eq_left lp,normalizedLowTriple]
    exact gate lp ok mp le (Nat.cast_nonneg j)
  change ENNReal.ofReal (M^θ) * μ E ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ E),← ENNReal.ofReal_mul (rpow_nonneg mp.le _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (4:ℝ)^θ*C)]
  apply ENNReal.ofReal_le_ofReal
  change M^θ * μ.real E ≤ _
  calc
    _ ≤ (4:ℝ)^θ*((m:ℝ)+1)^θ * μ.real E :=
      mul_le_mul_of_nonneg_right factor measureReal_nonneg
    _ ≤ _ := by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left H (by positivity)

theorem weighted_slope_cap {θ D : ℝ} (tp : 0 ≤ θ) (dp : 0 < D)
    (stat : StationaryPrefactor θ D) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ᶠ n in atTop, ∀ R : ℝ, ∀ S : Set LowTriple, MeasurableSet S →
      (∀ z ∈ S, min 0 z.1 ≤ -R) →
        (weightedQuarterLaw θ n).toMeasure S ≤ ENNReal.ofReal (exp (-R/64)) * B := by
  obtain ⟨A,k,af,H⟩ := quarter_base_cap tp dp stat
  refine ⟨dampingBill A k,slope_bill_finite af k,?_⟩
  filter_upwards [H] with n hn R S ms low
  rw [quarter_weighted_apply θ n ms]
  exact damped_mass_on (quarterBase θ n) (fun x => (quarterTriple n x).1) A k hn _
    ((measurable_of_countable _) ms) R (fun x hx => low _ hx)

#print axioms weighted_slope_cap
end KiwiLean.R007.BlockFourier.MacroBridge
