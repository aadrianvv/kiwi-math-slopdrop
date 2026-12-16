import KiwiLean.R189.WindingShell
import KiwiLean.R189.LatticeWindings

/-!
# Positive-probability selection for one R189 peel

The actual expected statistic is below 2−1/h, whereas the actual
failure probability of the norm shell is below 1/h. If the statistic
were at least two everywhere inside the shell, nonnegative summation
would contradict that expectation bound. Source PROOF.md:274.
-/

noncomputable section

open Set Module MeasureTheory
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.LatticeWindings KiwiLean.R189.WindingExpectation KiwiLean.R189.GaussianMoment
open KiwiLean.R189.PrimitiveBasis
open KiwiLean.R189.WindingOutsideScales KiwiLean.R189.WindingContraction
open KiwiLean.R189.WindingShellCore KiwiLean.R189.WindingShell

namespace KiwiLean.R189.WindingPeel

/-- The explicit probability surplus on the good event. The pointwise
statistic is compared with two minus the two disjoint failure indicators. -/
theorem event_below_two_mass_gt {ι : Type*} (p statistic : ι → ℝ)
    (pNonnegative : ∀ v, 0 ≤ p v) (probability : HasSum p 1)
    (statisticAtLeastOne : ∀ v, 1 ≤ statistic v)
    (moment : Summable fun v => p v * statistic v) (A : Set ι) {ε δ : ℝ}
    (failure : (∑' v, Aᶜ.indicator p v) ≤ ε)
    (expected : (∑' v, p v * statistic v) < 2 - (ε + δ)) :
    δ < ∑' v, (A ∩ {u | statistic u < 2}).indicator p v := by
  classical
  let bad := Aᶜ.indicator p
  let success := (A ∩ {u | statistic u < 2}).indicator p
  have indicatorSummable (S : Set ι) : Summable (S.indicator p) :=
    probability.summable.of_nonneg_of_le
      (fun v => by
        by_cases hv : v ∈ S
        · simpa only [Set.indicator_of_mem hv] using pNonnegative v
        · rw [Set.indicator_of_notMem hv])
      (fun v => by
        by_cases hv : v ∈ S
        · rw [Set.indicator_of_mem hv]
        · rw [Set.indicator_of_notMem hv]
          exact pNonnegative v)
  have badSummable : Summable bad := indicatorSummable _
  have successSummable : Summable success := indicatorSummable _
  have compare (v : ι) : (2 * p v - bad v) - success v ≤ p v * statistic v := by
    have one : p v ≤ p v * statistic v := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (statisticAtLeastOne v) (pNonnegative v)
    by_cases hv : v ∈ A
    · have badZero : bad v = 0 := Set.indicator_of_notMem (show v ∉ Aᶜ from fun b => b hv) _
      by_cases small : statistic v < 2
      · have yes : success v = p v := Set.indicator_of_mem
          (show v ∈ A ∩ {u | statistic u < 2} from ⟨hv, small⟩) _
        rw [badZero, yes, sub_zero, two_mul, add_sub_cancel_right]
        exact one
      · have no : success v = 0 := Set.indicator_of_notMem
          (show v ∉ A ∩ {u | statistic u < 2} from fun both => small both.2) _
        rw [badZero, no, sub_zero, sub_zero, mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (le_of_not_gt small) (pNonnegative v)
    · have badAll : bad v = p v := Set.indicator_of_mem (show v ∈ Aᶜ from hv) _
      have no : success v = 0 := Set.indicator_of_notMem
        (show v ∉ A ∩ {u | statistic u < 2} from fun both => hv both.1) _
      rw [badAll, no, sub_zero, two_mul, add_sub_cancel_right]
      exact one
  have firstSum := (probability.summable.mul_left 2).sub badSummable
  have compareSum := (firstSum.sub successSummable).tsum_le_tsum compare moment
  rw [firstSum.tsum_sub successSummable, (probability.summable.mul_left 2).tsum_sub badSummable,
    tsum_mul_left, probability.tsum_eq, mul_one] at compareSum
  change δ < ∑' v, success v
  change (∑' v, bad v) ≤ ε at failure
  linarith only [compareSum, failure, expected]

/-- Positive indicator mass produces a point of the actual event. -/
theorem exists_mem_of_event_mass_pos {ι : Type*} {p : ι → ℝ} {A : Set ι}
    (positive : 0 < ∑' v, A.indicator p v) : ∃ v, v ∈ A := by
  by_contra no
  have ident : A = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun v hv => no ⟨v, hv⟩
  have zero : (∑' v, A.indicator p v) = 0 := by rw [ident]; simp
  rw [zero] at positive
  exact (lt_irrefl _ positive)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Projection does not remove the zero Gaussian, and its other terms
form a summable series by the actual lattice projection bound. -/
theorem one_le_projected_theta (L : Submodule ℤ E) [DiscreteTopology L]
    {s : ℝ} (sPositive : 0 < s) (v : NonzeroPoint L) :
    1 ≤ theta (project (v.1 : E) L) s 0 := by
  have vNonzero : (v.1 : E) ≠ 0 := fun z => v.2 (Subtype.ext z)
  have series := summable_projected_gaussian L
    (div_pos Real.pi_pos (pow_pos sPositive 2)) v.1 vNonzero
  have term := series.le_tsum (0 : project (v.1 : E) L) (fun _ _ => Real.exp_nonneg _)
  simpa only [theta, shiftedGaussianMass, sub_zero, Submodule.coe_zero, norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Real.exp_zero] using term

omit [FiniteDimensional ℝ E] in
theorem windingIndex_pos_on_nonzero (L : Submodule ℤ E) [DiscreteTopology L]
    (v : NonzeroPoint L) : 0 < windingIndex L (v.1 : E) := by
  have vNonzero : (v.1 : E) ≠ 0 := fun z => v.2 (Subtype.ext z)
  obtain ⟨u, k, uNonzero, primitive, kPos, winding⟩ :=
    exists_positive_primitive_generator v.1 vNonzero
  simpa only [windingIndex_eq_of_primitive u uNonzero primitive kPos winding] using kPos

theorem one_le_projectionStatistic (L : Submodule ℤ E) [DiscreteTopology L]
    {s : ℝ} (sPositive : 0 < s) (v : NonzeroPoint L) :
    1 ≤ projectionStatistic L s v := by
  have indexLe : (1 : ℝ) ≤ (windingIndex L (v.1 : E) : ℝ) := by
    have n : 1 ≤ windingIndex L (v.1 : E) := windingIndex_pos_on_nonzero L v
    exact_mod_cast n
  calc
    _ = (1 : ℝ) * 1 := by norm_num
    _ ≤ _ := mul_le_mul indexLe (one_le_projected_theta L sPositive v) zero_le_one (Nat.cast_nonneg _)

/-- A nonzero sample with statistic below two has actual winding index
one, is primitive on its line, and has projected theta less than two. -/
theorem primitive_and_projected_small_of_statistic_lt_two (L : Submodule ℤ E)
    [DiscreteTopology L] {s : ℝ} (sPositive : 0 < s) (v : NonzeroPoint L)
    (statisticSmall : projectionStatistic L s v < 2) :
    windingIndex L (v.1 : E) = 1 ∧ SaturatedLine L v.1 ∧ theta (project (v.1 : E) L) s 0 < 2 := by
  have vNonzero : (v.1 : E) ≠ 0 := fun z => v.2 (Subtype.ext z)
  obtain ⟨u, k, uNonzero, primitive, kPos, winding⟩ :=
    exists_positive_primitive_generator v.1 vNonzero
  have index := windingIndex_eq_of_primitive u uNonzero primitive kPos winding
  have castSmall : (k : ℝ) < 2 := by
    calc
      _ ≤ (k : ℝ) * theta (project (v.1 : E) L) s 0 :=
        le_mul_of_one_le_right (Nat.cast_nonneg k) (one_le_projected_theta L sPositive v)
      _ < _ := by simpa only [projectionStatistic, index] using statisticSmall
  have kSmall : k < 2 := by exact_mod_cast castSmall
  have kOne : k = 1 := by omega
  have same : v.1 = u := Subtype.ext (by simpa only [kOne, Nat.cast_one, one_smul] using winding)
  refine ⟨index.trans kOne, ?_, ?_⟩
  · exact same.symm ▸ primitive
  · simpa only [projectionStatistic, index, kOne, Nat.cast_one, one_mul] using statisticSmall

/-- The intrinsic dual of the projected lattice has mass ≤2 at s:
it is precisely the original dual restricted to the perpendicular plane. -/
theorem projected_relative_dual_mass_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {σ B s : ℝ} (P : PeelScales (Module.finrank ℝ E) σ B s)
    (massDual : theta (integralDual L) σ 0 ≤ 2) (v : E) :
    theta (integralDual (project v L) ⊓ normalPlane v) s 0 ≤ 2 := by
  let D := integralDual L
  let S : Set D := {x | (x : E) ∈ normalPlane v}
  let : DiscreteTopology D := integralDual_discrete L
  let reindex : ↥(D ⊓ normalPlane v) ≃ S :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun y => ⟨y.1, ⟨y.1.2, y.2⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  have subsetMass :
      theta (D ⊓ normalPlane v) s 0 ≤ theta D s 0 := by
    rw [theta_eq_tsum_weight, theta_eq_tsum_weight]
    calc
      _ = ∑' y : S, gaussianWeight s (y.1 : E) :=
        reindex.tsum_eq (fun y : S => gaussianWeight s (y.1 : E))
      _ ≤ _ := (summable_gaussianWeight D P.s_positive).tsum_subtype_le _ S
        (fun _ => Real.exp_nonneg _)
  rw [dual_project]
  exact subsetMass.trans ((theta_mono_width D P.s_positive P.s_le_sigma).trans massDual)

variable [MeasurableSpace E] [BorelSpace E]

/-- The simultaneous good event has mass larger than 1/(4h), since the
genuine shell failure costs at most 3/(4h). -/
theorem goodShell_statistic_probability_gt (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {σ B s : ℝ} (P : PeelScales (Module.finrank ℝ E) σ B s)
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    1 / (4 * (Module.finrank ℝ E : ℝ)) <
      eventMass L B (goodShell L B ∩ {v | projectionStatistic L s v < 2}) := by
  have hPositive : 0 < Module.finrank ℝ E := (by decide : 0 < 8192).trans_le P.rankLarge
  have : Nontrivial L := nontrivial_of_finrank_pos
    (show 0 < Module.finrank ℤ L by rw [ZLattice.rank ℝ L]; exact hPositive)
  have expected := windingExpectation_lt_two_sub_rank_inv L P covolumeLower massL massDual
  have failed := eventMass_shell_failure_le L P massL massDual
  have totalBudget :
      3 / (4 * (Module.finrank ℝ E : ℝ)) + 1 / (4 * (Module.finrank ℝ E : ℝ)) =
        1 / (Module.finrank ℝ E : ℝ) := by ring
  exact event_below_two_mass_gt (sampleProbability B) (projectionStatistic L s)
    (sampleProbability_nonneg L B) (sampleProbability_hasSum_one L P.B_positive)
    (one_le_projectionStatistic L P.s_positive)
    (windingExpectation_hasSum L P.B_positive P.s_positive).summable
    (goodShell L B) failed (by rwa [totalBudget])

/-- The positive mass identifies a genuine point of the inclusive shell. -/
theorem exists_goodShell_statistic_lt_two (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {σ B s : ℝ} (P : PeelScales (Module.finrank ℝ E) σ B s)
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    ∃ v ∈ goodShell L B, projectionStatistic L s v < 2 := by
  have positive := (one_div_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 4) P.rank_real_positive)).trans
    (goodShell_statistic_probability_gt L P covolumeLower massL massDual)
  obtain ⟨v, hv⟩ := exists_mem_of_event_mass_pos (p := sampleProbability (L := L) B)
    (A := goodShell L B ∩ {v | projectionStatistic L s v < 2}) positive
  exact ⟨v, hv.1, hv.2⟩

/-- The source's primitive one-peel witness: a nonzero point with the
required length and projected small mass at the reduced scale s. This
does not yet assert the later adapted basis, a second match, or iteration. -/
theorem exists_primitive_in_shell_projected_small (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {σ B s : ℝ} (P : PeelScales (Module.finrank ℝ E) σ B s)
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    ∃ v ∈ goodShell L B, windingIndex L (v.1 : E) = 1 ∧ SaturatedLine L v.1 ∧
      theta (project (v.1 : E) L) s 0 < 2 := by
  obtain ⟨v, inShell, small⟩ := exists_goodShell_statistic_lt_two L P covolumeLower massL massDual
  exact ⟨v, inShell, primitive_and_projected_small_of_statistic_lt_two L P.s_positive v small⟩

end KiwiLean.R189.WindingPeel
