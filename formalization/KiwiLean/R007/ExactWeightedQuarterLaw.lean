import KiwiLean.R007.ExactRealizedCentralRecord
import KiwiLean.R007.ExactJointRankedTop
import KiwiLean.R007.ExactWeakRealizedPrice

/-! Exact independent low-wing representation of the normalized, double
area-pinned comparison probability. A fixed exponential damping of the
negative tolerance lets the low observable take values in a finite measure.
The opposite factor is paid by the late price. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT Temperature SharedIncoming
open scoped ENNReal Topology

abbrev LowTriple := ℝ × ℝ × ℝ
abbrev QuarterPair (n : ℕ) := ArrayPair (quarterSide (temperature n))
abbrev TwoQuarterPairs (n : ℕ) := QuarterPair n × QuarterPair n

def quarterTriple (n : ℕ) (u : QuarterPair n) : LowTriple :=
  if lp : 0 < quarterSide (temperature n) then
    normalizedLowTriple (temperature n) (temperature_pos n) lp u
  else 0

def quarterTriples (n : ℕ) := Prod.map (quarterTriple n) (quarterTriple n)

def slopeDamping (t : ℝ) : ℝ := exp (min 0 t / 32)

theorem slopeDamping_pos (t : ℝ) : 0 < slopeDamping t := exp_pos _

theorem slopeDamping_le_one (t : ℝ) : slopeDamping t ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (min_le_left _ _) (by norm_num))

def quarterDensity (θ : ℝ) (n : ℕ) (u : QuarterPair n) : ℝ≥0∞ :=
  ENNReal.ofReal ((temperature n) ^ θ * slopeDamping (quarterTriple n u).1)

def weightedQuarterPair (θ : ℝ) (n : ℕ) : FiniteMeasure (QuarterPair n) :=
  ⟨(pairLaw (originalTilt n) (quarterSide (temperature n))).withDensity (quarterDensity θ n),
   by
     apply isFiniteMeasure_withDensity
     apply ne_of_lt
     refine (lintegral_mono (g := fun _ => ENNReal.ofReal ((temperature n) ^ θ)) ?_).trans_lt ?_
     · intro x
       exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
         (Real.rpow_nonneg (temperature_pos n).le θ) (slopeDamping_le_one _))
     · simp⟩

def weightedQuarterLaw (θ : ℝ) (n : ℕ) : FiniteMeasure LowTriple :=
  (weightedQuarterPair θ n).map (quarterTriple n)

def QuarterWeightedLimit (θ : ℝ) : Prop :=
  ∃ ν : FiniteMeasure LowTriple, ν ≠ 0 ∧ Tendsto (weightedQuarterLaw θ) atTop (𝓝 ν)

def weightedQuarterSquare (θ : ℝ) (n : ℕ) : FiniteMeasure (TwoQuarterPairs n) :=
  (weightedQuarterPair θ n).prod (weightedQuarterPair θ n)

theorem weighted_triples_product (θ : ℝ) (n : ℕ) :
    (weightedQuarterSquare θ n).map (quarterTriples n) =
      (weightedQuarterLaw θ n).prod (weightedQuarterLaw θ n) :=
  (FiniteMeasure.map_prod_map _ _ (measurable_of_countable (quarterTriple n))
    (measurable_of_countable (quarterTriple n))).symm

def unpackQuarter (n w v : ℕ) (lp : 0 < quarterSide (temperature n))
    (z : TwoQuarterPairs n) : QuarterInput n :=
  ⟨w, v, lp, (z.1.1, z.2.2), (z.1.2, z.2.1)⟩

def twoDamping (z : LowTriple × LowTriple) : ℝ :=
  slopeDamping z.1.1 * slopeDamping z.2.1

theorem twoDamping_pos (z : LowTriple × LowTriple) : 0 < twoDamping z :=
  mul_pos (slopeDamping_pos _) (slopeDamping_pos _)

def compensatedPrice (n w v : ℕ) (z : TwoQuarterPairs n) : ℝ :=
  if lp : 0 < quarterSide (temperature n) then
    (unpackQuarter n w v lp z).price / twoDamping (quarterTriples n z)
  else 0

theorem unpackQuarter_obs (n w v : ℕ) (lp : 0 < quarterSide (temperature n))
    (z : TwoQuarterPairs n) :
    (unpackQuarter n w v lp z).obs =
      (loc (temperature n) (quarterSide (temperature n) + w),
       loc (temperature n) (quarterSide (temperature n) + v), quarterTriples n z) := by
  simp only [unpackQuarter, QuarterInput.obs, quarterTriples, Prod.map, quarterTriple, dite_eq_left lp]

theorem low_product_price (θ : ℝ) (n w v : ℕ) (lp : 0 < quarterSide (temperature n)) :
    trueScaledPair θ n (quarterSide (temperature n) + w) (quarterSide (temperature n) + v) =
      ∫ z, compensatedPrice n w v z ∂(weightedQuarterSquare θ n).toMeasure := by
  let L := quarterSide (temperature n)
  let q := originalTilt n
  let μ := pairLaw q L
  let ν := (tailPairLaw q L w).prod (tailPairLaw q L v)
  let E := fun z : TwoQuarterPairs n =>
    late5Event (u := w) (v := v) n L (earlyFive lp (z.1.1, z.2.2) (z.1.2, z.2.1))
  have eq : sidePairPrice q (L + w) (L + v) n = ∫⁻ z, ν (E z) ∂(μ.prod μ) := by
    refine (genuine_five_price q n L w v lp).trans ?_
    exact (oriented_early_law q L).lintegral_comp (measurable_of_countable (fun z => ν (E z)))
  have mass : (sidePairPrice q (L + w) (L + v) n).toReal = ∫ z, ν.real (E z) ∂(μ.prod μ) := by
    rw [eq]
    exact (integral_toReal (measurable_of_countable (fun z => ν (E z))).aemeasurable
      (ae_of_all _ fun z => measure_lt_top ν (E z))).symm
  let ρ := quarterDensity θ n
  have dens : (weightedQuarterSquare θ n).toMeasure =
      (μ.prod μ).withDensity (fun z => ρ z.1 * ρ z.2) :=
    prod_withDensity (measurable_of_countable ρ) (measurable_of_countable ρ)
  change twoSideScale θ n * (sidePairPrice q (L + w) (L + v) n).toReal = _
  rw [mass, ← integral_const_mul, dens, integral_withDensity_eq_integral_toReal_smul
      (measurable_of_countable (fun z : TwoQuarterPairs n => ρ z.1 * ρ z.2)) (ae_of_all _ fun z =>
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have non (u : QuarterPair n) : 0 ≤ (temperature n) ^ θ * slopeDamping (quarterTriple n u).1 :=
    mul_nonneg (rpow_nonneg (temperature_pos n).le _) (slopeDamping_pos _).le
  have scale : (temperature n) ^ (2 * θ) = (temperature n) ^ θ * (temperature n) ^ θ := by
    rw [two_mul, Real.rpow_add (temperature_pos n)]
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_mul, compensatedPrice, dite_eq_left lp, twoSideScale, scale]
  simp only [ρ, quarterDensity, ENNReal.toReal_ofReal (non _)]
  change _ = _ * (originalScale n ^ 2 * ν.real (E z) / twoDamping (quarterTriples n z))
  have h := (twoDamping_pos (quarterTriples n z)).ne'
  field_simp
  unfold twoDamping quarterTriples
  simp only [Prod.map]
  ring

#print axioms low_product_price
end KiwiLean.R007.BlockFourier.MacroBridge
