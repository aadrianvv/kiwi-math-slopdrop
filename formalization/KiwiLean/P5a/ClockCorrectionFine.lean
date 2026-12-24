module

public import KiwiLean.P5a.ClockCorrection
public import KiwiLean.P5a.FineReduction
public import KiwiLean.P5a.Interpolate

/-! # Moving targets and the fine-level reduction

The spatial location on a retained interval is the clipped elapsed-clock
fraction scaled to the node width. Its noise uses linear interpolation
between neighboring integer targets. The correction identity removes
the deterministic error hypothesis from the remaining policy estimates. -/

@[expose] public section
namespace KiwiLean.P5a.ClockGrid
open MeasureTheory Finset Real
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {n d m s : ℕ} {r : ℤ} {z : ℕ → ℤ} {S : ℕ → ℝ} {K : ℝ → ℝ} {c ρ B : ℝ}

/-- The clipped elapsed fraction. No root correction is needed. -/
noncomputable def canonicalFraction (K : ℝ → ℝ) (S : ℕ → ℝ) (z : ℕ → ℤ)
    (n : ℕ) (r : ℤ) (d : ℕ) (c : ℝ) : TargetNoise
  | 0, _ => fun _ => 0
  | m + 1, q =>
    ClockCut.fraction (parentClock K S r d q) (c * width d (m + 1))
      (edgeTime z n (left r d q)) (edgeTime z n (left r d q + width d (m + 1)))

noncomputable def canonicalTarget (K : ℝ → ℝ) (S : ℕ → ℝ) (z : ℕ → ℤ)
    (n : ℕ) (r : ℤ) (d : ℕ) (c : ℝ) : TargetNoise := fun m p t =>
  left r d p + width d m * canonicalFraction K S z n r d c m p t

theorem canonicalTarget_bounds (p : ClockNode m) (t : ℕ) :
    canonicalTarget K S z n r d c m p t ∈
      Set.Icc (left r d p : ℝ) (left r d p + (width d m : ℝ)) := by
  have hf : canonicalFraction K S z n r d c m p t ∈ Set.Icc (0 : ℝ) 1 := by
    cases m with
    | zero => simp [canonicalFraction]
    | succ m => exact ClockCut.fraction_bounds _ _ _ _ _
  have hw : 0 ≤ (width d m : ℝ) := Nat.cast_nonneg _
  exact ⟨le_add_of_nonneg_right (mul_nonneg hw hf.1),
    add_le_add_right (mul_le_of_le_one_right hw hf.2) _⟩

theorem canonicalTarget_mono (hK : ∀ x, 0 ≤ K x) (hc : 0 < c) (hC : ∀ x, K x ≤ c / 2)
    (S : ℕ → ℝ) (z : ℕ → ℤ) (n : ℕ) (r : ℤ) (d : ℕ) (p : ClockNode m) :
    Monotone (canonicalTarget K S z n r d c m p) := by
  have hf : Monotone (canonicalFraction K S z n r d c m p) := by
    cases m with
    | zero => rw [canonicalFraction]; exact monotone_const
    | succ m => exact (parentClock_valid hK hc hC S r d p).fraction_mono _ _
  exact fun _ _ ht => add_le_add_right (mul_le_mul_of_nonneg_left (hf ht) (Nat.cast_nonneg _)) _

/-- Noise of the moving target evaluated on the given path. -/
noncomputable def canonicalNoise (μ : Measure Ω) (X : Ω → ℝ) (S : ℕ → ℝ)
    (z : ℕ → ℤ) (n : ℕ) (r : ℤ) (d : ℕ) (c : ℝ) : TargetNoise := fun m p t =>
  interpolatedNoise μ X (S t) (canonicalTarget (clock μ X) S z n r d c m p t)
    (S (t+1) - S t)

/-- These are the four remaining policy estimates for a given choice of
target noise. The two endpoint estimates are absolute correction costs. -/
structure PolicyEstimates (D C T : ClockTree) (ρ B : ℝ) (s d : ℕ) : Prop where
  first : (𝔼 p, |C s p|) ≤ ρ / 32
  last : (𝔼 p, |C d p|) ≤ ρ / 32
  cost : ∀ m ∈ Ico s d, (𝔼 p, clockWeight ρ (D m p) * T m p) ≤
    B * ρ ^ (1 / 3 : ℝ) * √(codingFactor (ρ ^ (1 / 3 : ℝ)) (levelLoss ρ D) m)
  weights : ∀ m ∈ Ico s d, weightChange ρ D C m ≤
    levelLoss ρ D (m + 1) / 2 + B * ρ ^ (1 / 3 : ℝ)

/-- Canonical cuts supply the remaining deterministic field of FineControl,
for arbitrary choices of the moving noise on the realized path. -/
noncomputable def canonicalFineControl [IsProbabilityMeasure μ] (hX : Integrable X μ)
    (hμ : ∫ ω, X ω ∂μ = 0) (hc : 0 < c) (hc' : (∫ ω, |X ω| ∂μ) ≤ c / 2)
    (hz : Monotone z) (hB : 4 * c + 4 ≤ B) (Y : TargetNoise)
    (h : PolicyEstimates (density (clock μ X) S z n r d)
      (canonicalCorrection μ X S z n r d c Y)
      (canonicalComparison μ X S z n r d c Y) ρ B s d) :
    FineControl (density (clock μ X) S z n r d) ρ B s d where
  correction := canonicalCorrection μ X S z n r d c Y
  comparison := canonicalComparison μ X S z n r d c Y
  first := h.first
  last := h.last
  error := fun _ hm p =>
    (canonical_correction_error hX hμ hc hc' hz S n r (mem_Ico.mp hm).2 p Y).trans hB
  cost := h.cost
  weights := h.weights

end KiwiLean.P5a.ClockGrid
