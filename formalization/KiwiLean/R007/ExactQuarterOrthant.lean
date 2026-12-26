import KiwiLean.R007.ExactWeightedQuarterLaw
import KiwiLean.R007.ExactTwoAreaLowCoordinates
import KiwiLean.R007.OrdinarySlopeMarkedOuter
import KiwiLean.R007.OrdinaryAreaSum

/-! Reflection puts the slope test and the terminal lower bound in
the same orientation. The total area is invariant under reflection. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT Temperature Gaussian BlockApprox
open scoped ENNReal Topology

def lowOrthant (r s d : ℝ) : Set LowTriple :=
  {z | r ≤ z.1 ∧ s ≤ z.2.1 + z.2.2 ∧ d ≤ z.2.1 - z.2.2}

def slopeThreshold (M r : ℝ) (k : ℕ) : ℝ := r * sqrt M * k

def areaMarks {M : ℝ} (p : 0 < M) (m : ℕ) (s d : ℝ) : Set (ArrayPair m) :=
  {v | s ≤ wingTotal M p v ∧ d ≤ rdgap m v / (M * sqrt M)}

theorem slope_reflection {m : ℕ} (hm : 0 < m) {M : ℝ} (mp : 0 < M) (r : ℝ) (v : ArrayPair m) :
    r ≤ cutTolerance hm (contrastRow v.swap) / sqrt M ↔
      v ∈ ordinaryEarlyComparison m m (slopeThreshold M r) := by
  rw [le_div_iff₀ (sqrt_pos.mpr mp),tolerance_ge_iff]
  have cut (k : ℕ) : (cutOfContrast k (contrastRow v.swap):ℝ) = rdgap k v := by
    rw [contrast_cut]; unfold rdgap; push_cast; rfl
  simp_rw [cut]
  constructor
  · exact fun h k _ hk => h k hk
  · intro h k hk
    rcases Nat.eq_zero_or_pos k with z|pos
    · subst k
      simp [rdgap,cappedMass]
    exact h k pos hk

theorem orthant_reflection {m : ℕ} (hm : 0 < m) {M : ℝ} (mp : 0 < M) (r s d : ℝ)
    (v : ArrayPair m) :
    normalizedLowTriple M mp hm v.swap ∈ lowOrthant r s d ↔
      v ∈ ordinaryEarlyComparison m m (slopeThreshold M r) ∩ areaMarks mp m s d := by
  simp only [normalizedLowTriple, lowOrthant, Set.mem_ofPred_eq, areaMarks, Set.mem_inter_iff,
    slope_reflection hm mp, wingTotal, true_centered_area_diff mp, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm]

theorem quarter_orthant_mass {n : ℕ} (lp : 0 < quarterSide (temperature n)) (r s d : ℝ) :
    let m := quarterSide (temperature n)
    let M := temperature n
    let μ := pairLaw (originalTilt n) m
    μ.real (quarterTriple n ⁻¹' lowOrthant r s d) =
      μ.real (ordinaryEarlyComparison m m (slopeThreshold M r) ∩ areaMarks (temperature_pos n) m s d) := by
  intro m M μ
  have swap : MeasurePreserving Prod.swap μ μ := Measure.measurePreserving_swap
  rw [← global_packet_event swap _ MeasurableSet.of_discrete]
  apply congrArg μ.real
  ext v
  simp only [mem_preimage,quarterTriple,dite_eq_left lp]
  exact orthant_reflection lp (temperature_pos n) r s d v

#print axioms quarter_orthant_mass
end KiwiLean.R007.BlockFourier.MacroBridge
