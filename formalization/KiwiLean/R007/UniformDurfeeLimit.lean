import KiwiLean.R007.ExactSizeSideLaw
import KiwiLean.R007.CoupledUniform

/-! Local Gaussian asymptotics for the Durfee square of an ordinary uniform
partition of n. The identity before taking the limit holds at any tilt. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory YoungDiagram Filter Real Set KiwiLean.R007.BlockFourier
open scoped ENNReal Topology

local instance (n : ℕ) : MeasurableSpace (Nat.Partition n) := ⊤
local instance (n : ℕ) : DiscreteMeasurableSpace (Nat.Partition n) :=
  inferInstanceAs (@DiscreteMeasurableSpace (Nat.Partition n) ⊤)

def uniformSideMass (n d : ℕ) : ℝ :=
  (uniformOn (univ : Set (Nat.Partition n))).real {p | side (ofPartition p) = d}

theorem uniformSideMass_eq (n d : ℕ) (q : Tilt) :
    uniformSideMass n d =
      (sideLaw q).real {d} * (pairLaw q d).real (sizeFiber n d) /
        (boltzLaw q).real (atArea n) := by
  let S := {u : DurfeeCode | u.d = d}
  have joint : boltzLaw q (atArea n ∩ S) = sideLaw q {d} * pairLaw q d (sizeFiber n d) := by
    have fiber : atSide q d (atArea n) = pairLaw q d (sizeFiber n d) := by
      rw [atSide, Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
      rfl
    have mass : sideLaw q {d} = boltzLaw q S := by
      rw [sideLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton d)]
      rfl
    rw [mass, inter_comm, boltz_side, boltzLaw, Measure.smul_apply, smul_eq_mul,
      boltzWeight_slice q d _ (fun _ h => h.1), atSide_supported, fiber, mul_assoc]
  have code : uniformSideMass n d = (cond (boltzLaw q) (atArea n)).real S := by
    rw [← partition_uniform_arrays, measureReal_def, Measure.map_apply (measurable_of_countable _)
      MeasurableSet.of_discrete]
    rfl
  rw [code, measureReal_def, cond_apply MeasurableSet.of_discrete, joint]
  simp only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_inv]
  ring

theorem uniform_durfee_local_limit (d : ℕ → ℕ) {x : ℝ}
    (loclim : Tendsto (fun n => loc (temperature n) (d n)) atTop (𝓝 x)) :
    Tendsto (fun n => sqrt (temperature n) * uniformSideMass n (d n)) atTop
      (𝓝 (exp (-posteriorSlope b (clock b) * x ^ 2) / sqrt (π / posteriorSlope b (clock b)))) := by
  apply (exact_size_side_local d loclim).congr
  intro n
  rw [uniformSideMass_eq n (d n) (originalTilt n)]
  ring

/-- Uniformly spread each integer side over its rescaled lattice cell. -/
def uniformSideDensity (n : ℕ) (x : ℝ) : ℝ :=
  let s := sqrt (temperature n)
  (Ici (0 : ℝ)).indicator (fun z => s * uniformSideMass n ⌊z * s⌋₊) (x + b * s)

theorem uniformSideDensity_eq (n : ℕ) (x : ℝ) :
    uniformSideDensity n x = scaledJointSide n x /
      (originalScale n * (boltzLaw (originalTilt n)).real (atArea n)) := by
  unfold uniformSideDensity scaledJointSide dequantized
  by_cases h : x + b * sqrt (temperature n) ∈ Ici (0 : ℝ)
  · rw [indicator_of_mem h, indicator_of_mem h, uniformSideMass_eq _ _ (originalTilt n)]
    let d := indexedSide (temperature n) x
    change sqrt (temperature n) * ((sideLaw (originalTilt n)).real {d} *
      (pairLaw (originalTilt n) d).real (sizeFiber n d) /
      (boltzLaw (originalTilt n)).real (atArea n)) =
      sqrt (temperature n) * (sideLaw (originalTilt n)).real {d} *
      (originalScale n * (pairLaw (originalTilt n) d).real (sizeFiber n d)) /
      (originalScale n * (boltzLaw (originalTilt n)).real (atArea n))
    rw [← mul_assoc, mul_right_comm _ (originalScale n), mul_comm _ (originalScale n),
      mul_div_mul_left _ _ (scale_pos_of_integer n).ne']
    ring
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul, zero_div]

theorem uniform_durfee_L1 :
    Tendsto (fun n => ∫ x, |uniformSideDensity n x -
      exp (-posteriorSlope b (clock b) * x ^ 2) / sqrt (π / posteriorSlope b (clock b))|)
      atTop (𝓝 0) := by
  simp_rw [uniformSideDensity_eq]
  exact exact_size_side_L1

#print axioms uniformSideMass_eq
#print axioms uniform_durfee_L1
#print axioms uniform_durfee_local_limit
end KiwiLean.R007.SideCLT
