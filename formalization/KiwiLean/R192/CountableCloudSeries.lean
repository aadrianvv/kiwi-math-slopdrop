module

public import KiwiLean.R192.FiniteCloudReplacement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-!
# R192 §2: absolute convergence and PSD completion of a normalized cloud

The operator norm of a positive semidefinite real matrix is at
most its trace. A PSD matrix series summing to the identity is
therefore absolutely summable, as is every Bernoulli-selected
subseries. For the finite replacement theorem, append the actual
PSD residual to each finite prefix. This last slot preserves exact
normalization and its contribution tends to zero, even when the
label choosing it varies with the prefix length.
-/

namespace KiwiLean.R192.CountableCloudSeries

open Matrix Filter MeasureTheory
open R192.MixedDiscriminantPositivity R192.BernoulliReplacement
open R192.FiniteCloudReplacement
open scoped MatrixOrder Matrix.Norms.L2Operator BigOperators Topology

noncomputable section

variable {n : ℕ}

/-- At a PSD matrix the largest absolute eigenvalue is bounded
by the sum of all the nonnegative eigenvalues. -/
theorem norm_le_trace {A : Slot n} (hA : A.PosSemidef) : ‖A‖ ≤ A.trace := by
  let h := hA.isHermitian
  have unitaryNorm : ‖A‖ = ‖h.eigenvalues‖ := by
    conv_lhs => rw [h.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    rfl
  rw [unitaryNorm]
  refine (pi_norm_le_iff_of_nonneg hA.trace_nonneg).2 (fun i => ?_)
  rw [Real.norm_of_nonneg (hA.eigenvalues_nonneg i), h.trace_eq_sum_eigenvalues]
  exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- The PSD assumption upgrades unconditional summability to
absolute summability in the matrix operator norm. -/
theorem summable_norm {ι : Type*} {V : ι → Slot n}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Slot n)) :
    Summable (fun j => ‖V j‖) := by
  let τ : Slot n →L[ℝ] ℝ := (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap
  have trHasSum : HasSum (fun j => (V j).trace) ((1 : Slot n).trace) := τ.hasSum total
  exact Summable.of_nonneg_of_le (fun j => norm_nonneg (V j))
    (fun j => norm_le_trace (hV j).posSemidef) trHasSum.summable

/-- The actual selected subseries, on any index set on which it
converges. Later lemmas prove that it always converges for a
normalized PSD cloud. -/
def colored {ι : Type*} (V : ι → Slot n) (η : ι → Bool) : Slot n :=
  ∑' j, indicator (η j) • V j

theorem colored_hasSum {ι : Type*} {V : ι → Slot n}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Slot n)) (η : ι → Bool) :
    HasSum (fun j => indicator (η j) • V j) (colored V η) := by
  apply Summable.hasSum
  apply (summable_norm hV total).of_norm_bounded
  intro j
  cases η j <;> simp [indicator]

theorem colored_mem_interval {ι : Type*} {V : ι → Slot n}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Slot n)) (η : ι → Bool) :
    colored V η ∈ Set.Icc (0 : Slot n) 1 := by
  let W := fun j => indicator (η j) • V j
  have Wnonneg (j : ι) : 0 ≤ W j := by
    cases hb : η j <;> simp [W, indicator, hb, hV]
  have Wbound (j : ι) : W j ≤ V j := by
    cases hb : η j <;> simp [W, indicator, hb, hV]
  let h := colored_hasSum hV total η
  refine ⟨?_, ?_⟩
  · exact h.tsum_eq ▸ tsum_nonneg Wnonneg
  · rw [← h.tsum_eq, ← total.tsum_eq]
    exact h.summable.tsum_le_tsum Wbound total.summable

/-- Measurability may be used jointly in the cloud and its colors;
unconditional summability is not required to define this readout. -/
theorem measurable_colored {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    {V : Ω → ι → Slot n} {η : Ω → ι → Bool}
    (hV : ∀ j, Measurable (fun x => V x j)) (hη : Measurable η) :
    Measurable (fun x => colored (V x) (η x)) := by
  apply Measurable.tsum
  intro j
  have hm : Measurable (fun x => indicator (η x j)) :=
    (measurable_of_countable indicator).comp ((measurable_pi_apply j).comp hη)
  exact hm.smul (hV j)

def colorPrefix (V : ℕ → Slot n) (η : ℕ → Bool) (m : ℕ) : Slot n :=
  ∑ j ∈ Finset.range m, indicator (η j) • V j

/-- Leftover mass of the uncolored prefix. -/
def residual (V : ℕ → Slot n) (m : ℕ) : Slot n :=
  1 - ∑ j ∈ Finset.range m, V j

theorem residual_nonneg {V : ℕ → Slot n}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Slot n)) (m : ℕ) :
    0 ≤ residual V m :=
  sub_nonneg.mpr (sum_le_hasSum (Finset.range m) (fun j _ => hV j) total)

theorem residual_tendsto {V : ℕ → Slot n} (total : HasSum V (1 : Slot n)) :
    Tendsto (residual V) atTop (𝓝 0) := by
  have fixed : Tendsto (fun _ : ℕ => (1 : Slot n)) atTop (𝓝 1) := tendsto_const_nhds
  change Tendsto (fun m => (1 : Slot n) - ∑ j ∈ Finset.range m, V j) atTop (𝓝 0)
  simpa only [sub_self] using fixed.sub total.tendsto_sum_nat

/-- The prefix of length m, with its single PSD completion at m. -/
def completedCloud (V : ℕ → Slot n) (m : ℕ) (j : ↥(Finset.range (m+1))) : Slot n :=
  if (j : ℕ) < m then V j else residual V m

theorem completedCloud_nonneg {V : ℕ → Slot n}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Slot n)) (m : ℕ)
    (j : ↥(Finset.range (m+1))) : 0 ≤ completedCloud V m j := by
  unfold completedCloud
  split_ifs
  · exact hV j
  · exact residual_nonneg hV total m

theorem completedCloud_total (V : ℕ → Slot n) (m : ℕ) :
    ∑ j, completedCloud V m j = 1 := by
  unfold completedCloud
  rw [Finset.sum_coe_sort (Finset.range (m+1))
    (fun j : ℕ => if j < m then V j else residual V m),
    Finset.sum_range_succ, ite_eq_right (Nat.lt_irrefl m)]
  have prefixEq :
      (∑ j ∈ Finset.range m, if j < m then V j else residual V m) =
        ∑ j ∈ Finset.range m, V j := by
    exact Finset.sum_congr rfl (fun j hj => ite_eq_left (Finset.mem_range.mp hj))
  rw [prefixEq, residual, add_sub_cancel]

/-- Apply the original independent labels to the completed cloud. -/
def completedColor (V : ℕ → Slot n) (η : ℕ → Bool) (m : ℕ) : Slot n :=
  selected (completedCloud V m) ((Finset.range (m+1)).restrict η)

theorem completedColor_mem_interval {V : ℕ → Slot n}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Slot n))
    (η : ℕ → Bool) (m : ℕ) :
    completedColor V η m ∈ Set.Icc (0 : Slot n) 1 :=
  selected_mem_interval _ (completedCloud_nonneg hV total m)
    (completedCloud_total V m) _

theorem completedColor_eq (V : ℕ → Slot n) (η : ℕ → Bool) (m : ℕ) :
    completedColor V η m = colorPrefix V η m + indicator (η m) • residual V m := by
  unfold completedColor selected completedCloud colorPrefix
  change (∑ j : ↥(Finset.range (m+1)),
    indicator (η j) • (if (j : ℕ) < m then V j else residual V m)) = _
  rw [Finset.sum_coe_sort (Finset.range (m+1))
    (fun j : ℕ => indicator (η j) • (if j < m then V j else residual V m)),
    Finset.sum_range_succ, ite_eq_right (Nat.lt_irrefl m)]
  congr 1
  exact Finset.sum_congr rfl (fun j hj => by rw [ite_eq_left (Finset.mem_range.mp hj)])

theorem completedColor_tendsto {V : ℕ → Slot n}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Slot n)) (η : ℕ → Bool) :
    Tendsto (completedColor V η) atTop (𝓝 (colored V η)) := by
  have tail : Tendsto (fun m => indicator (η m) • residual V m) atTop (𝓝 (0 : Slot n)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.1 (residual_tendsto total))
    cases η m <;> simp [indicator]
  have sum := (colored_hasSum hV total η).tendsto_sum_nat.add tail
  have limit : Tendsto (fun m => colorPrefix V η m + indicator (η m) • residual V m)
      atTop (𝓝 (colored V η)) := by simpa only [colorPrefix, add_zero] using sum
  exact limit.congr (fun m => (completedColor_eq V η m).symm)

end
end KiwiLean.R192.CountableCloudSeries
