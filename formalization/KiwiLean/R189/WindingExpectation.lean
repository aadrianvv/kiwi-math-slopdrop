module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import KiwiLean.R189.WindingMassComparison

@[expose] public section

/-!
# R189: the normalized winding expectation (10)

The sampling weight at a nonzero vector v is its ordinary width-B
Gaussian weight divided by ‖v‖. In the all-windings identity (9),
the projection statistic contributes the reciprocal factor ‖v‖/s.
After cancellation, the summands are exactly the width-B weights times
the width-s translated masses, integrated over [-1/2,1/2].

Their integrals can be summed by a constant-in-τ Gaussian majorant.
Adding the nonnegative v=0 term then gives E(τ). The exact normalized
coefficient is Z/(sW); the source's bound (8) substitutes the finite
correction (1-1/Z)^(-3/2), without invoking asymptotic notation.
-/

namespace KiwiLean.R189.WindingExpectation

open Set MeasureTheory Module
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeWindings
open KiwiLean.R189.LatticeGaussianPoisson KiwiLean.R189.WindingMassComparison

noncomputable section

local notation "leftEnd" => (-(1 / 2) : ℝ)
local notation "rightEnd" => (1 / 2 : ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sample space excludes exactly the zero lattice point. -/
abbrev NonzeroPoint (L : Submodule ℤ E) := {v : L // v ≠ 0}

/-- The ordinary width-B weight, before the inverse-norm tilt. -/
def widthWeight {L : Submodule ℤ E} (B : ℝ) (v : L) : ℝ :=
  Real.exp (-(Real.pi / B ^ 2) * ‖(v : E)‖ ^ 2)

def sampleWeight {L : Submodule ℤ E} (B : ℝ) (v : NonzeroPoint L) : ℝ :=
  widthWeight B v.1 / ‖(v.1 : E)‖

def sampleNormalizer (L : Submodule ℤ E) (B : ℝ) : ℝ :=
  ∑' v : NonzeroPoint L, sampleWeight B v

def sampleProbability {L : Submodule ℤ E} (B : ℝ) (v : NonzeroPoint L) : ℝ :=
  sampleWeight B v / sampleNormalizer L B

/-- The left side of (9), as a function of a sampled vector. -/
def projectionStatistic (L : Submodule ℤ E) (s : ℝ) (v : NonzeroPoint L) : ℝ :=
  (windingIndex L (v.1 : E) : ℝ) * theta (project (v.1 : E) L) s 0

def windingExpectation (L : Submodule ℤ E) (B s : ℝ) : ℝ :=
  ∑' v : NonzeroPoint L, sampleProbability B v * projectionStatistic L s v

/-- The v-th term of the fold of E(τ) before integrating in τ. -/
def foldedTerm {L : Submodule ℤ E} (B s : ℝ) (v : L) (τ : ℝ) : ℝ :=
  widthWeight B v * theta L s (τ • (v : E))

omit [InnerProductSpace ℝ E] in
private theorem ambient_nonzero {L : Submodule ℤ E} (v : NonzeroPoint L) :
    (v.1 : E) ≠ 0 :=
  fun h => v.property (Subtype.ext h)

omit [InnerProductSpace ℝ E] in
/-- Actual discreteness supplies a common lower bound on nonzero norms. -/
private theorem exists_positive_norm_floor (L : Submodule ℤ E) [DiscreteTopology L] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : NonzeroPoint L, δ ≤ ‖(v.1 : E)‖ := by
  obtain ⟨δ, δPositive, small⟩ :=
    Metric.isOpen_iff.mp (isOpen_discrete ({(0 : L)} : Set L))
      (0 : L) (Set.mem_singleton _)
  refine ⟨δ, δPositive, fun v => le_of_not_gt fun tooSmall => ?_⟩
  have inBall : v.1 ∈ Metric.ball (0 : L) δ := by
    change dist (v.1 : E) (0 : E) < δ
    simpa only [dist_eq_norm, sub_zero] using tooSmall
  exact v.property (Set.mem_singleton_iff.mp (small inBall))

variable [FiniteDimensional ℝ E]

theorem widthWeight_summable (L : Submodule ℤ E) [DiscreteTopology L]
    {B : ℝ} (BPositive : 0 < B) :
    Summable (widthWeight (L := L) B) := by
  change Summable (fun v : L => Real.exp (-(Real.pi / B ^ 2) * ‖(v : E)‖ ^ 2))
  simpa only [sub_zero] using
    summable_shifted_gaussian L (div_pos Real.pi_pos (pow_pos BPositive 2)) (0 : E)

theorem sampleWeight_summable (L : Submodule ℤ E) [DiscreteTopology L]
    {B : ℝ} (BPositive : 0 < B) :
    Summable (sampleWeight (L := L) B) := by
  obtain ⟨δ, δPositive, floorBound⟩ := exists_positive_norm_floor L
  have base : Summable fun v : NonzeroPoint L => widthWeight B v.1 :=
    (widthWeight_summable L BPositive).comp_injective Subtype.val_injective
  refine (base.div_const δ).of_nonneg_of_le
    (fun v => div_nonneg (Real.exp_nonneg _) (norm_nonneg (v.1 : E))) ?_
  intro v
  exact div_le_div_of_nonneg_left (Real.exp_nonneg _) δPositive (floorBound v)

theorem sampleNormalizer_pos (L : Submodule ℤ E) [DiscreteTopology L] [Nontrivial L]
    {B : ℝ} (BPositive : 0 < B) :
    0 < sampleNormalizer L B := by
  obtain ⟨v, vNonzero⟩ := exists_ne (0 : L)
  let v' : NonzeroPoint L := ⟨v, vNonzero⟩
  have positive : 0 < sampleWeight B v' :=
    div_pos (Real.exp_pos _) (norm_pos_iff.mpr (ambient_nonzero v'))
  exact positive.trans_le ((sampleWeight_summable L BPositive).le_tsum v'
    (fun u _ => div_nonneg (Real.exp_nonneg _) (norm_nonneg (u.1 : E))))

/-- The sample law is genuinely normalized, not merely weighted. -/
theorem sampleProbability_hasSum_one (L : Submodule ℤ E) [DiscreteTopology L] [Nontrivial L]
    {B : ℝ} (BPositive : 0 < B) :
    HasSum (sampleProbability (L := L) B) 1 := by
  have WPositive := sampleNormalizer_pos L BPositive
  have scaled : HasSum (sampleProbability (L := L) B)
      (sampleNormalizer L B / sampleNormalizer L B) :=
    (sampleWeight_summable L BPositive).hasSum.div_const (sampleNormalizer L B)
  rwa [div_self WPositive.ne'] at scaled

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem sampleProbability_nonneg (L : Submodule ℤ E) (B : ℝ) (v : NonzeroPoint L) :
    0 ≤ sampleProbability B v :=
  div_nonneg (div_nonneg (Real.exp_nonneg _) (norm_nonneg (v.1 : E)))
    (tsum_nonneg fun u => div_nonneg (Real.exp_nonneg _) (norm_nonneg (u.1 : E)))

/-- Exchange a countable series with the interval integral using a
summable, constant-in-τ majorant; also certify the sum is integrable. -/
private theorem integrate_bounded_series {ι : Type*} [Countable ι]
    (term : ι → ℝ → ℝ) (bound : ι → ℝ)
    (termInt : ∀ i, IntervalIntegrable (term i) volume leftEnd rightEnd)
    (termNonneg : ∀ i τ, 0 ≤ term i τ)
    (termLe : ∀ i τ, term i τ ≤ bound i) (boundSum : Summable bound) :
    IntervalIntegrable (fun τ => ∑' i, term i τ) volume leftEnd rightEnd ∧
      HasSum (fun i => ∫ τ in leftEnd..rightEnd, term i τ)
        (∫ τ in leftEnd..rightEnd, ∑' i, term i τ) := by
  have pointSum (τ : ℝ) : Summable fun i => term i τ :=
    boundSum.of_nonneg_of_le (fun i => termNonneg i τ) (fun i => termLe i τ)
  let μ : Measure ℝ := volume.restrict (uIoc leftEnd rightEnd)
  have termMeas (i : ι) : AEStronglyMeasurable (term i) μ := (termInt i).def'.1
  have sumMeas : AEStronglyMeasurable (fun τ => ∑' i, term i τ) μ :=
    (AEMeasurable.tsum fun i => (termMeas i).aemeasurable).aestronglyMeasurable
  have constantInt : IntervalIntegrable (fun _ : ℝ => ∑' i, bound i) volume leftEnd rightEnd :=
    intervalIntegrable_const
  have sumInt : IntervalIntegrable (fun τ => ∑' i, term i τ) volume leftEnd rightEnd := by
    apply intervalIntegrable_iff.mpr (constantInt.def'.mono' sumMeas ?_)
    exact ae_of_all μ fun τ => by
      rw [Real.norm_of_nonneg (tsum_nonneg fun i => termNonneg i τ)]
      exact (pointSum τ).tsum_le_tsum (fun i => termLe i τ) boundSum
  refine ⟨sumInt, ?_⟩
  exact intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun i _ => bound i) termMeas
    (fun i => ae_of_all _ fun τ _ => by
      rw [Real.norm_of_nonneg (termNonneg i τ)]
      exact termLe i τ)
    (ae_of_all _ fun _ _ => boundSum) constantInt
    (ae_of_all _ fun τ _ => (pointSum τ).hasSum)

/-- The folded sum over any injectively indexed collection of lattice
vectors, with norm budget θ_s(L) times the width-B weights. -/
theorem foldedTerm_integral_exchange (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Countable ι] (index : ι ↪ L)
    {B s : ℝ} (BPositive : 0 < B) (sPositive : 0 < s) :
    IntervalIntegrable (fun τ => ∑' i, foldedTerm B s (index i) τ) volume leftEnd rightEnd ∧
      HasSum (fun i => ∫ τ in leftEnd..rightEnd, foldedTerm B s (index i) τ)
        (∫ τ in leftEnd..rightEnd, ∑' i, foldedTerm B s (index i) τ) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have integrableTerm (i : ι) :
      IntervalIntegrable (foldedTerm B s (index i)) volume leftEnd rightEnd := by
    by_cases isZero : index i = 0
    · rw [isZero]
      change IntervalIntegrable (fun τ => widthWeight B (0 : L) *
        theta L s (τ • ((0 : L) : E))) volume leftEnd rightEnd
      simp only [Submodule.coe_zero, smul_zero]
      exact intervalIntegrable_const
    · have realNonzero : (index i : E) ≠ 0 := fun h => isZero (Subtype.ext h)
      exact ((all_windings_identity L (index i) realNonzero sPositive).1).const_mul
        (widthWeight B (index i))
  refine integrate_bounded_series (fun i => foldedTerm B s (index i))
    (fun i => widthWeight B (index i) * theta L s 0) integrableTerm ?_ ?_ ?_
  · intro i τ
    exact mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun _ => Real.exp_nonneg _)
  · intro i τ
    exact mul_le_mul_of_nonneg_left (theta_le_at_origin L sPositive (τ • (index i : E)))
      (Real.exp_nonneg _)
  · exact ((widthWeight_summable L BPositive).comp_injective index.injective).mul_right
      (theta L s 0)

/-- Exact cancellation against (9) on the nonzero sample space,
before adding the v=0 term. The expectation series genuinely converges. -/
theorem windingExpectation_hasSum (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [Nontrivial L] {B s : ℝ} (BPositive : 0 < B) (sPositive : 0 < s) :
    HasSum (fun v : NonzeroPoint L => sampleProbability B v * projectionStatistic L s v)
      ((s * sampleNormalizer L B)⁻¹ *
        (∫ τ in leftEnd..rightEnd, ∑' v : NonzeroPoint L, foldedTerm B s v.1 τ)) := by
  let index : NonzeroPoint L ↪ L := ⟨Subtype.val, Subtype.val_injective⟩
  have exchange := (foldedTerm_integral_exchange L index BPositive sPositive).2
  have WPositive := sampleNormalizer_pos L BPositive
  refine (exchange.mul_left ((s * sampleNormalizer L B)⁻¹)).congr_fun fun v => ?_
  have vectorPositive := norm_pos_iff.mpr (ambient_nonzero v)
  have statistic :
      projectionStatistic L s v =
        (‖(v.1 : E)‖ / s) * (∫ τ in leftEnd..rightEnd, theta L s (τ • (v.1 : E))) :=
    (all_windings_identity L v.1 (ambient_nonzero v) sPositive).2
  change sampleProbability B v * projectionStatistic L s v =
    (s * sampleNormalizer L B)⁻¹ * (∫ τ in leftEnd..rightEnd, foldedTerm B s v.1 τ)
  simp only [statistic, foldedTerm, intervalIntegral.integral_const_mul, sampleProbability, sampleWeight]
  field_simp [sPositive.ne', vectorPositive.ne', WPositive.ne']

/-- The exact normalized estimate underlying (10), before using (8).
The zero vector is only added to the bounding integral, not to the law. -/
theorem windingExpectation_normalized_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [Nontrivial L] {B s : ℝ} (BPositive : 0 < B) (sPositive : 0 < s) :
    let Z := theta L B 0
    let W := sampleNormalizer L B
    IntervalIntegrable (fun τ => windingJointMass L B s τ / Z) volume leftEnd rightEnd ∧
      windingExpectation L B s ≤ Z / (s * W) *
        (∫ τ in leftEnd..rightEnd, windingJointMass L B s τ / Z) := by
  intro Z W
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let index : NonzeroPoint L ↪ L := ⟨Subtype.val, Subtype.val_injective⟩
  have WPositive : 0 < W := sampleNormalizer_pos L BPositive
  have ZPositive : 0 < Z := zero_lt_one.trans_le (one_le_theta L BPositive)
  have foldAll (τ : ℝ) :
      (∑' v : L, foldedTerm B s v τ) = windingJointMass L B s τ :=
    (windingPairWeight_sum_by_v L BPositive sPositive τ).tsum_eq.symm
  have allInt := (foldedTerm_integral_exchange L (Function.Embedding.refl L) BPositive sPositive).1
  have eInt : IntervalIntegrable (fun τ => windingJointMass L B s τ) volume leftEnd rightEnd := by
    change IntervalIntegrable (fun τ => ∑' v : L, foldedTerm B s v τ) volume leftEnd rightEnd at allInt
    simpa only [foldAll] using allInt
  have subsetInt := (foldedTerm_integral_exchange L index BPositive sPositive).1
  have compare (τ : ℝ) :
      (∑' v : NonzeroPoint L, foldedTerm B s v.1 τ) ≤ windingJointMass L B s τ := by
    have rowSum : Summable fun v : L => foldedTerm B s v τ :=
      ((widthWeight_summable L BPositive).mul_right (theta L s 0)).of_nonneg_of_le
        (fun _ => mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun _ => Real.exp_nonneg _))
        (fun v => mul_le_mul_of_nonneg_left (theta_le_at_origin L sPositive (τ • (v : E)))
          (Real.exp_nonneg _))
    rw [← foldAll τ]
    exact rowSum.tsum_subtype_le _ {v : L | v ≠ 0}
      (fun _ => mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun _ => Real.exp_nonneg _))
  have intLe := intervalIntegral.integral_mono (by norm_num : leftEnd ≤ rightEnd)
    subsetInt eInt compare
  refine ⟨by simpa only [div_eq_mul_inv] using eInt.mul_const Z⁻¹, ?_⟩
  calc
    windingExpectation L B s = (s * W)⁻¹ *
        (∫ τ in leftEnd..rightEnd, ∑' v : NonzeroPoint L, foldedTerm B s v.1 τ) :=
      (windingExpectation_hasSum L BPositive sPositive).tsum_eq
    _ ≤ (s * W)⁻¹ * (∫ τ in leftEnd..rightEnd, windingJointMass L B s τ) :=
      mul_le_mul_of_nonneg_left intLe (inv_nonneg.mpr (mul_pos sPositive WPositive).le)
    _ = _ := by
      rw [intervalIntegral.integral_div]
      field_simp [ZPositive.ne', sPositive.ne', WPositive.ne']

/-- Zero and one actual nonzero point make the width-B mass strictly greater than one. -/
theorem one_lt_theta_of_nontrivial (L : Submodule ℤ E) [DiscreteTopology L] [Nontrivial L]
    {B : ℝ} (BPositive : 0 < B) : 1 < theta L B 0 := by
  classical
  obtain ⟨v, vNonzero⟩ := exists_ne (0 : L)
  have pairSum : (∑ u ∈ ({0, v} : Finset L), widthWeight B u) ≤ ∑' u : L, widthWeight B u :=
    (widthWeight_summable L BPositive).sum_le_tsum ({0, v} : Finset L)
      (fun _ _ => Real.exp_nonneg _)
  have zeroValue : widthWeight B (0 : L) = 1 := by simp [widthWeight]
  rw [Finset.sum_pair vNonzero.symm, zeroValue] at pairSum
  have thetaSum : (∑' u : L, widthWeight B u) = theta L B 0 := by
    simp only [widthWeight, theta, shiftedGaussianMass, sub_zero]
  rw [thetaSum] at pairSum
  exact (lt_add_of_pos_right 1 (Real.exp_pos _)).trans_le pairSum

/-- Equation (10) with the exact finite correction, assuming its
displayed lower bound (8) for W. No big-O estimate is needed here. -/
theorem winding_expectation_eq_ten_from_eight (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial L]
    {B s : ℝ} (BPositive : 0 < B) (sPositive : 0 < s) :
    let Z := theta L B 0
    let W := sampleNormalizer L B
    let radius := Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * Real.pi))
    let correction := (1 - 1 / Z) ^ ((3 : ℝ) / 2)
    Z / (B * radius) * correction ≤ W →
      windingExpectation L B s ≤ (radius * (B / s) / correction) *
        (∫ τ in leftEnd..rightEnd, windingJointMass L B s τ / Z) := by
  intro Z W radius correction samplingLower
  let : Nontrivial E := Function.Injective.nontrivial (f := (fun v : L => (v : E)))
    Subtype.val_injective
  have rankPositive : 0 < (Module.finrank ℝ E : ℝ) :=
    Nat.cast_pos.mpr (Module.finrank_pos_iff.mpr inferInstance)
  have radiusPositive : 0 < radius :=
    Real.sqrt_pos.2 (div_pos rankPositive Real.two_pi_pos)
  have ZGreaterOne : 1 < Z := one_lt_theta_of_nontrivial L BPositive
  have ZPositive : 0 < Z := zero_lt_one.trans ZGreaterOne
  have correctionPositive : 0 < correction :=
    Real.rpow_pos_of_pos (sub_pos.mpr ((div_lt_iff₀ ZPositive).mpr (by simpa using ZGreaterOne))) _
  have lowerPositive : 0 < s * (Z / (B * radius) * correction) :=
    mul_pos sPositive (mul_pos (div_pos ZPositive (mul_pos BPositive radiusPositive)) correctionPositive)
  have coefficient :
      Z / (s * W) ≤ radius * (B / s) / correction := by
    calc
      _ ≤ Z / (s * (Z / (B * radius) * correction)) :=
        div_le_div_of_nonneg_left ZPositive.le lowerPositive
          (mul_le_mul_of_nonneg_left samplingLower sPositive.le)
      _ = _ := by
        field_simp [ZPositive.ne', sPositive.ne', BPositive.ne', radiusPositive.ne',
          correctionPositive.ne']
  have eNonnegative (τ : ℝ) : 0 ≤ windingJointMass L B s τ :=
    tsum_nonneg fun _ => Real.exp_nonneg _
  have integralNonnegative : 0 ≤ ∫ τ in leftEnd..rightEnd, windingJointMass L B s τ / Z :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) fun τ =>
      div_nonneg (eNonnegative τ) ZPositive.le
  exact (windingExpectation_normalized_le L BPositive sPositive).2.trans
    (mul_le_mul_of_nonneg_right coefficient integralNonnegative)

end
end KiwiLean.R189.WindingExpectation
