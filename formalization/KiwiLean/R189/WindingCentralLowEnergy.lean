import KiwiLean.R189.CentralPowerKernel
import KiwiLean.R189.WindingCentralHighEnergy

/-!
# Low-energy sum in the central winding kernel

This is the summation step at R189 PROOF.md:264–269. The low-energy
point subtype is actually finite by discreteness and the displayed energy
ceiling. The origin contributes one to the damped mass; each nonzero term
loses a common factor 2^(-190/h) by the literal mass hypothesis.
-/

noncomputable section

open Set Module MeasureTheory
open KiwiLean.R189.CentralPowerKernel KiwiLean.R189.WindingCentralReduction
open KiwiLean.R189.WindingCentralHighEnergy KiwiLean.R189.WindingOutsideScales
open KiwiLean.R189.GaussianMoment KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.SmallScaleGaussian KiwiLean.R189.MatchedProjection

namespace KiwiLean.R189.WindingCentralLowEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The low-energy terms lie in a bounded ball, which meets a discrete
lattice in finitely many points. -/
theorem lowEnergyPoints_finite (L : Submodule ℤ E) [DiscreteTopology L] {σ : ℝ}
    (σPositive : 0 < σ) : Finite (LowEnergyPoint L σ) := by
  let H : ℝ := Module.finrank ℝ E
  let R := Real.sqrt (((2 / 5 : ℝ) * H) * σ ^ 2 / Real.pi)
  let ballPoints : Set E := Metric.closedBall 0 R ∩ (L : Set E)
  have ballPointsFinite : ballPoints.Finite := by
    change (Metric.closedBall (0 : E) R ∩ L.toAddSubgroup).Finite
    have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  have : Finite ballPoints := ballPointsFinite.to_subtype
  have member (z : LowEnergyPoint L σ) : (z.1 : E) ∈ ballPoints := by
    refine ⟨?_, z.1.property⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    have energy := z.property
    change Real.pi * ‖(z.1 : E)‖ ^ 2 / σ ^ 2 ≤ (2 / 5 : ℝ) * H at energy
    apply (le_div_iff₀ Real.pi_pos).mpr
    have bound := (div_le_iff₀ (pow_pos σPositive 2)).mp energy
    simpa only [mul_comm (‖(z.1 : E)‖ ^ 2)] using bound
  let embed : LowEnergyPoint L σ → ballPoints := fun z => ⟨z.1, member z⟩
  exact Finite.of_injective embed fun x y xy => Subtype.ext (Subtype.ext (congrArg (fun w : ballPoints => (w : E)) xy))

/-- The final damping in the source contribution for one vector. -/
def dampedWeight (H σ : ℝ) (z : E) : ℝ :=
  Real.exp (-centralEnergy σ z - 190 * centralEnergy σ z / H)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem exp_neg_energy_eq_weight (σ : ℝ) (z : E) :
    Real.exp (-centralEnergy σ z) = gaussianWeight σ z := by
  unfold centralEnergy gaussianWeight
  congr 1
  ring

/-- Nonzero vectors have energy at least log 2, by the source's
primal theta mass bound and the opposite vector symmetry. -/
theorem nonzero_energy_least (L : Submodule ℤ E) [DiscreteTopology L] {σ : ℝ}
    (σPositive : 0 < σ) (massL : theta L σ 0 ≤ 2) (z : L) (zNonzero : z ≠ 0) :
    Real.log 2 ≤ centralEnergy σ (z : E) := by
  have half := nonzero_gaussianWeight_le_half L σPositive massL z zNonzero
  have expLe : Real.exp (-centralEnergy σ (z : E)) ≤ Real.exp (-Real.log 2) := by
    rw [exp_neg_energy_eq_weight, Real.exp_neg, Real.exp_log (by norm_num)]
    simpa only [one_div] using half
  exact neg_le_neg_iff.mp (Real.exp_le_exp.mp expLe)

/-- Sum the actual low-energy spectrum. In the comparison denoted by
`d`, zero pays just one, and the entire nonzero Gaussian mass is at
most one; the latter follows by inserting the origin into that finite sum. -/
theorem dampedLowMass_le (L : Submodule ℤ E) [DiscreteTopology L] {σ : ℝ}
    (σPositive : 0 < σ) (hPositive : 0 < (Module.finrank ℝ E : ℝ))
    (massL : theta L σ 0 ≤ 2) :
    (∑' z : LowEnergyPoint L σ, dampedWeight (Module.finrank ℝ E : ℝ) σ (z.1 : E)) ≤
      1 + (2 : ℝ) ^ (-190 / (Module.finrank ℝ E : ℝ)) := by
  let H : ℝ := Module.finrank ℝ E
  let d := Real.exp (-(190 * Real.log 2 / H))
  have dNonnegative : 0 ≤ d := Real.exp_nonneg _
  have dFormula : d = (2 : ℝ) ^ (-190 / H) := by
    unfold d
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  classical
  let _ : Fintype (LowEnergyPoint L σ) := @Fintype.ofFinite _ (lowEnergyPoints_finite L σPositive)
  let z0 : LowEnergyPoint L σ := ⟨0, by
    change centralEnergy σ ((0 : L) : E) ≤ (2 / 5 : ℝ) * H
    calc
      _ = 0 := by simp [centralEnergy]
      _ ≤ _ := mul_nonneg (by norm_num) hPositive.le⟩
  let S : Finset (LowEnergyPoint L σ) := Finset.univ.erase z0
  let embed : LowEnergyPoint L σ ↪ L := ⟨Subtype.val, Subtype.val_injective⟩
  have zeroNotIn : (0 : L) ∉ S.map embed := by
    intro mem
    obtain ⟨z, hz, he⟩ := Finset.mem_map.mp mem
    have same : z = z0 := Subtype.ext he
    exact (Finset.ne_of_mem_erase hz) same
  have zeroWeight : gaussianWeight σ ((0 : L) : E) = 1 := by simp [gaussianWeight]
  have remainingMass : (∑ z ∈ S, gaussianWeight σ (z.1 : E)) ≤ 1 := by
    have included :=
      (summable_gaussianWeight L σPositive).sum_le_tsum
        (insert (0 : L) (S.map embed)) (fun z _ => Real.exp_nonneg _)
    change (∑ i ∈ insert (0 : L) (S.map embed), gaussianWeight σ (i : E)) ≤
      ∑' i : L, gaussianWeight σ (i : E) at included
    rw [← theta_eq_tsum_weight L σ, Finset.sum_insert zeroNotIn, zeroWeight, Finset.sum_map]
      at included
    change 1 + (∑ z ∈ S, gaussianWeight σ (z.1 : E)) ≤ theta L σ 0 at included
    linarith only [included, massL]
  have pointwise (z : LowEnergyPoint L σ) (hz : z ∈ S) :
      dampedWeight H σ (z.1 : E) ≤ d * gaussianWeight σ (z.1 : E) := by
    have zNonzero : z.1 ≠ 0 := fun h => (Finset.ne_of_mem_erase hz) (Subtype.ext h)
    have floor := nonzero_energy_least L σPositive massL z.1 zNonzero
    have exponent : -(190 * centralEnergy σ (z.1 : E) / H) ≤ -(190 * Real.log 2 / H) :=
      neg_le_neg (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left floor (by norm_num)) hPositive.le)
    unfold dampedWeight
    rw [Real.exp_sub, exp_neg_energy_eq_weight, mul_comm d]
    exact mul_le_mul_of_nonneg_left
      (by rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr exponent) (Real.exp_nonneg _)
  have zeroDamped : dampedWeight H σ (z0.1 : E) = 1 := by
    simp [dampedWeight, z0, centralEnergy]
  have split :
      (∑ z : LowEnergyPoint L σ, dampedWeight H σ (z.1 : E)) =
        1 + ∑ z ∈ S, dampedWeight H σ (z.1 : E) := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ z0)]
    rw [Finset.sum_insert (Finset.notMem_erase _ _), zeroDamped]
  change (∑' z : LowEnergyPoint L σ, dampedWeight H σ (z.1 : E)) ≤ _
  rw [tsum_fintype, split, ← dFormula]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ z ∈ S, d * gaussianWeight σ (z.1 : E) := Finset.sum_le_sum fun z hz => pointwise z hz
    _ = d * ∑ z ∈ S, gaussianWeight σ (z.1 : E) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left remainingMass dNonnegative

/-- Actual central low-energy contribution in (12), including its leading
square root. The full low-energy sum is integrated as a finite sum. -/
theorem centralLowKernel_integral_le (L : Submodule ℤ E) [DiscreteTopology L] {σ : ℝ}
    (σPositive : 0 < σ) (hLarge : 8192 ≤ Module.finrank ℝ E)
    (massL : theta L σ 0 ≤ 2) :
    IntervalIntegrable (centralLowKernel L σ) volume (-1) 1 ∧
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * Real.pi)) *
          (∫ u : ℝ in (-1 : ℝ)..1, centralLowKernel L σ u) ≤
        Real.sqrt ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) *
          (1 + (2 : ℝ) ^ (-190 / (Module.finrank ℝ E : ℝ))) := by
  let H : ℝ := Module.finrank ℝ E
  have hLarge' : (8192 : ℝ) ≤ H := by
    change (8192 : ℝ) ≤ (Module.finrank ℝ E : ℝ)
    exact_mod_cast hLarge
  have hPositive : 0 < H := by linarith
  let radius := Real.sqrt (H / (2 * Real.pi))
  let scale := Real.sqrt (H / (H - 2))
  let term : LowEnergyPoint L σ → ℝ → ℝ := fun z u =>
    centralY u ^ (-H / 2) * centralEnergyTerm σ u (z.1 : E)
  let _ : Fintype (LowEnergyPoint L σ) := @Fintype.ofFinite _ (lowEnergyPoints_finite L σPositive)
  have finiteKernel : centralLowKernel L σ = fun u => ∑ z : LowEnergyPoint L σ, term z u := by
    funext u
    unfold centralLowKernel
    rw [tsum_fintype, Finset.mul_sum]
  have termContinuous (z : LowEnergyPoint L σ) : Continuous (term z) := by
    have yContinuous : Continuous centralY := by unfold centralY; fun_prop
    exact (yContinuous.rpow_const (fun u => Or.inl (centralY_positive u).ne')).mul
      (Real.continuous_exp.comp (continuous_const.div yContinuous
        fun u => (centralY_positive u).ne'))
  have sumIntegrable : IntervalIntegrable (centralLowKernel L σ) volume (-1) 1 := by
    rw [finiteKernel]
    exact (continuous_finsetSum _ fun z _ => termContinuous z).intervalIntegrable _ _
  refine ⟨sumIntegrable, ?_⟩
  have termIntegral (z : LowEnergyPoint L σ) :
      radius * (∫ u : ℝ in (-1 : ℝ)..1, term z u) ≤ scale * dampedWeight H σ (z.1 : E) := by
    have energyNonnegative : 0 ≤ centralEnergy σ (z.1 : E) := by unfold centralEnergy; positivity
    exact lowEnergy_term_integral_le hLarge' energyNonnegative z.property
  change radius * (∫ u : ℝ in (-1 : ℝ)..1, centralLowKernel L σ u) ≤ _
  rw [finiteKernel, intervalIntegral.integral_finsetSum (fun z _ => (termContinuous z).intervalIntegrable _ _),
    Finset.mul_sum]
  calc
    _ ≤ ∑ z : LowEnergyPoint L σ, scale * dampedWeight H σ (z.1 : E) :=
      Finset.sum_le_sum fun z _ => termIntegral z
    _ = scale * ∑' z : LowEnergyPoint L σ, dampedWeight H σ (z.1 : E) := by
      rw [tsum_fintype, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (dampedLowMass_le L σPositive hPositive massL) (Real.sqrt_nonneg _)

variable [MeasurableSpace E] [BorelSpace E]

/-- Exact central numerical bound, combining the complete low-energy sum
and the separate high-energy chapter. No outside or shell estimate used. -/
theorem centralKernel_integral_bound (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {σ B s : ℝ} (P : PeelScales (Module.finrank ℝ E) σ B s)
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * Real.pi)) *
          (∫ u : ℝ in (-1 : ℝ)..1, centralKernel L σ u) ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) *
          (1 + (2 : ℝ) ^ (-190 / (Module.finrank ℝ E : ℝ))) +
        Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * Real.pi)) *
          (40 * Real.exp (-(Module.finrank ℝ E : ℝ) / 50)) := by
  have low := centralLowKernel_integral_le L P.sigmaPositive P.rankLarge massL
  have high := centralHighKernel_integral_le L P covolumeLower massL massDual
  have split :
      centralKernel L σ = fun u => centralLowKernel L σ u + centralHighKernel L σ u :=
    funext (centralKernel_split_low_high L P.sigmaPositive)
  rw [split, intervalIntegral.integral_add low.1 high.1, mul_add]
  exact add_le_add low.2 (mul_le_mul_of_nonneg_left high.2 (Real.sqrt_nonneg _))

end KiwiLean.R189.WindingCentralLowEnergy
