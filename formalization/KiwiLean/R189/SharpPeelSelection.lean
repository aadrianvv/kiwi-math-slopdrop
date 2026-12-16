import KiwiLean.R189.SharpShell
import KiwiLean.R189.WindingPeel
import KiwiLean.R189.IntrinsicProjection

/-!
# R189 small peels: from the sharp expectation to an actual peel

SMALL-PEELS.md §1.4, lines 241–253. The checked shell failure costs
0.003/H. An expectation at most 2−0.01/H leaves positive mass for
the inclusive shell and statistic below two, hence an actual
primitive vector. The projected dual is the original dual restricted
to the normal plane, not a separately supposed mass bound.
-/

noncomputable section

open MeasureTheory Module Set
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.GaussianMoment KiwiLean.R189.LatticeWindings
open KiwiLean.R189.WindingExpectation KiwiLean.R189.WindingShell KiwiLean.R189.WindingShellCore
open KiwiLean.R189.PrimitiveBasis
open KiwiLean.R189.WindingPeel KiwiLean.R189.IntrinsicProjection
open KiwiLean.R189.SharpShellCore KiwiLean.R189.SharpShell

namespace KiwiLean.R189.SharpPeelSelection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual intrinsic dual mass is bounded by restriction and width
monotonicity. No coarse scale premise is used. -/
theorem projected_intrinsic_dual_mass_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {v : E} (vNonzero : v ≠ 0)
    {σ s : ℝ} (sPositive : 0 < s) (sLe : s ≤ σ)
    (massDual : theta (integralDual L) σ 0 ≤ 2) :
    theta (integralDual (intrinsicProject L v)) s 0 ≤ 2 := by
  let D := integralDual L
  let S : Set D := {x | (x : E) ∈ normalPlane v}
  let : DiscreteTopology D := integralDual_discrete L
  let reindex : ↥(D ⊓ normalPlane v) ≃ S :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun y => ⟨y.1, ⟨y.1.2, y.2⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  have subset : theta (D ⊓ normalPlane v) s 0 ≤ theta D s 0 := by
    rw [theta_eq_tsum_weight, theta_eq_tsum_weight]
    calc
      _ = ∑' y : S, gaussianWeight s (y.1 : E) :=
        reindex.tsum_eq (fun y : S => gaussianWeight s (y.1 : E))
      _ ≤ _ := (summable_gaussianWeight D sPositive).tsum_subtype_le _ S
        (fun _ => Real.exp_nonneg _)
  rw [intrinsic_dual_theta_eq_ambient L vNonzero]
  exact subset.trans ((theta_mono_width D sPositive sLe).trans massDual)

variable [MeasurableSpace E] [BorelSpace E]

/-- Real shell selection from the actual expected winding statistic.
It already returns the geometric intrinsic masses required by the
matched-pair composition. The sharp expectation is an explicit input. -/
theorem sharp_peel_of_expectation_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {β σ B s : ℝ} (P : ShellScales (Module.finrank ℝ E) σ B)
    (σLeOne : σ ≤ 1) (rankBudget : 2 + β ≤ β * (Module.finrank ℝ E : ℝ))
    (BUpper : B ≤ 200 * σ ^ (-1 - β)) (widthPower : 4 * σ ^ (-β) ≤ B * σ)
    (sPositive : 0 < s) (sLe : s ≤ σ)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2)
    (expected : windingExpectation L B s ≤
      2 - (1 / 100 : ℝ) / (Module.finrank ℝ E : ℝ)) :
    ∃ v ∈ goodShell L B, windingIndex L (v.1 : E) = 1 ∧ SaturatedLine L v.1 ∧
      theta (intrinsicProject L (v.1 : E)) s 0 < 2 ∧
      theta (integralDual (intrinsicProject L (v.1 : E))) s 0 ≤ 2 := by
  let h := Module.finrank ℝ E
  let H := (h : ℝ)
  let ε : ℝ := (3 / 1000 : ℝ) / H
  let δ : ℝ := (1 / 200 : ℝ) / H
  let success := goodShell L B ∩ {v | projectionStatistic L s v < 2}
  have hPositive : 0 < h := (by norm_num : 0 < 8192).trans_le P.rankLarge
  let : Nontrivial L := nontrivial_of_finrank_pos
    (show 0 < Module.finrank ℤ L by rw [ZLattice.rank ℝ L]; exact hPositive)
  have fail : eventMass L B (goodShell L B)ᶜ ≤ ε :=
    sharp_shell_failure_le L P σLeOne rankBudget BUpper widthPower massL massDual
  have margin : ε + δ < (1 / 100 : ℝ) / H := by
    calc
      _ = (1 / 125 : ℝ) / H := by dsimp only [ε, δ]; ring
      _ < _ := div_lt_div_of_pos_right (by norm_num) P.rank_real_positive
  have strictExpectation : windingExpectation L B s < 2 - (ε + δ) :=
    expected.trans_lt (sub_lt_sub_left margin 2)
  have successLe : δ < eventMass L B success := by
    exact event_below_two_mass_gt (sampleProbability B) (projectionStatistic L s)
      (sampleProbability_nonneg L B) (sampleProbability_hasSum_one L P.bPositive)
      (one_le_projectionStatistic L sPositive)
      (windingExpectation_hasSum L P.bPositive sPositive).summable
      (goodShell L B) fail strictExpectation
  have successPositive := (div_pos (by norm_num : (0 : ℝ) < 1 / 200) P.rank_real_positive).trans successLe
  obtain ⟨v, hv⟩ := exists_mem_of_event_mass_pos (p := sampleProbability (L := L) B)
    (A := success) successPositive
  have vNonzero : (v.1 : E) ≠ 0 := fun z => v.2 (Subtype.ext z)
  obtain ⟨index, primitive, projected⟩ :=
    primitive_and_projected_small_of_statistic_lt_two L sPositive v hv.2
  exact ⟨v, hv.1, index, primitive,
    (intrinsic_theta_eq_ambient L vNonzero s).trans_lt projected,
    projected_intrinsic_dual_mass_le L vNonzero sPositive sLe massDual⟩

end KiwiLean.R189.SharpPeelSelection
