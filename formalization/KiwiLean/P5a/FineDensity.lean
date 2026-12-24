module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.Tactic.Linarith

/-!
# From a density to fine-bin probabilities

A unit cell for the original increment contributes to only finitely many
translated cells after rescaling. Counting those shifts gives summability.
-/

@[expose] public section
namespace KiwiLean.P5a.FineBins

open MeasureTheory Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A probability bound uniform in the starting position and the fine bin. -/
def Envelope (X : Ω → ℝ) (μ : Measure Ω) (a : ℤ → ℝ) : Prop :=
  ∀ (z : ℤ) (x y : ℝ) (M : ℕ), 0 < M → (z : ℝ) ≤ y → y + 1 / (M : ℝ) ≤ z + 1 →
    μ.real {ω | y ≤ x + X ω ∧ x + X ω < y + 1 / (M : ℝ)} ≤ a ⌊x - (z : ℝ)⌋ / M

variable {X : Ω → ℝ} {μ : Measure Ω} {g : ℝ → ℝ≥0∞} {b : ℤ → ℝ≥0∞} {c : ℝ}

/-- Possible values of the sum of the current shift and the rescaled
integer part of the increment, on a hit. -/
private noncomputable def offsets (c : ℝ) : Finset ℤ := Finset.Icc (-⌈c⌉ - 2) 1

private noncomputable def weight (c : ℝ) (b : ℤ → ℝ≥0∞) (j : ℤ) : ℝ≥0∞ :=
  ∑' i : ℤ, if j + ⌊c * i⌋ ∈ offsets c then b i else 0

private theorem weight_sum (c : ℝ) (hs : (∑' i, b i) < ∞) :
    (∑' j, weight c b j) ≠ ∞ := by
  have he (i : ℤ) : (∑' j : ℤ, if j + ⌊c * i⌋ ∈ offsets c then b i else 0) =
      ((offsets c).card : ℝ≥0∞) * b i := by
    refine ((Equiv.addRight ⌊c * i⌋).tsum_eq (fun j => if j ∈ offsets c then b i else 0)).trans ?_
    rw [tsum_eq_sum (s := offsets c) (fun _ hj => ite_eq_right hj),
      ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl (fun _ hj => ite_eq_left hj)
  unfold weight
  rw [ENNReal.tsum_comm]
  simp_rw [he, ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (by simp) hs.ne

private theorem mem_offsets (hc : 0 < c) {z : ℤ} {x y w u : ℝ}
    (hy : (z : ℝ) ≤ y) (hy' : y + w ≤ z + 1)
    (hu : u ∈ Ico ((y-x)/c) ((y+w-x)/c)) :
    ⌊x - (z : ℝ)⌋ + ⌊c * (⌊u⌋ : ℝ)⌋ ∈ offsets c := by
  have hl := (div_le_iff₀ hc).mp hu.1
  have hh := (lt_div_iff₀ hc).mp hu.2
  have h₁ := mul_lt_mul_of_pos_left (Int.lt_floor_add_one u) hc
  have h₂ := mul_le_mul_of_nonneg_left (Int.floor_le u) hc.le
  apply Finset.mem_Icc.mpr
  constructor
  · rw [← Int.cast_le (R := ℝ)]
    push_cast
    linarith [Int.lt_floor_add_one (x - z), Int.lt_floor_add_one (c * (⌊u⌋ : ℝ)), Int.le_ceil c]
  · rw [← Int.cast_le (R := ℝ)]
    push_cast
    linarith [Int.floor_le (x - z), Int.floor_le (c * (⌊u⌋ : ℝ))]

private theorem weight_bound (hc : 0 < c)
    (hg : ∀ i : ℤ, ∀ᵐ u ∂volume.restrict (Icc (i : ℝ) (i+1)), g u ≤ b i)
    {z : ℤ} {x y w : ℝ} (hy : (z : ℝ) ≤ y) (hy' : y + w ≤ z + 1) :
    ∀ᵐ u ∂volume.restrict (Ico ((y-x)/c) ((y+w-x)/c)), g u ≤ weight c b ⌊x - (z : ℝ)⌋ := by
  have h : ∀ᵐ u ∂volume, ∀ i : ℤ, u ∈ Icc (i : ℝ) (i+1) → g u ≤ b i :=
    ae_all_iff.mpr fun i => (ae_restrict_iff' measurableSet_Icc).mp (hg i)
  rw [ae_restrict_iff' measurableSet_Ico]
  filter_upwards [h] with u hu hu'
  apply le_trans (hu ⌊u⌋ ⟨Int.floor_le u, (Int.lt_floor_add_one u).le⟩)
  unfold weight
  refine le_trans ?_ (ENNReal.le_tsum ⌊u⌋)
  exact (ite_eq_left (mem_offsets hc hy hy' hu')).symm.le

/-- A summable family of almost-everywhere unit-cell bounds suffices, even
when the clock argument uses a positively rescaled increment. -/
theorem exists_envelope_of_unit_bounds (hX : AEMeasurable X μ)
    (hlaw : μ.map X = volume.withDensity g)
    (hg : ∀ i : ℤ, ∀ᵐ u ∂volume.restrict (Icc (i : ℝ) (i+1)), g u ≤ b i)
    (hs : (∑' i, b i) < ∞) (hc : 0 < c) :
    ∃ a : ℤ → ℝ, (∀ j, 0 ≤ a j) ∧ Summable a ∧ Envelope (fun ω => c * X ω) μ a := by
  have hfin := weight_sum c hs
  refine ⟨fun j => (weight c b j).toReal / c,
    fun _ => div_nonneg ENNReal.toReal_nonneg hc.le, (ENNReal.summable_toReal hfin).div_const c, ?_⟩
  intro z x y M hM hy hy'
  let w := 1 / (M : ℝ)
  let A := weight c b ⌊x - (z : ℝ)⌋
  have hA : A ≠ ∞ := ENNReal.ne_top_of_tsum_ne_top hfin _
  have heq : {ω | y ≤ x + c * X ω ∧ x + c * X ω < y + w} =
      X ⁻¹' Ico ((y-x)/c) ((y+w-x)/c) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_Ico, div_le_iff₀ hc, lt_div_iff₀ hc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  unfold Measure.real
  rw [heq, ← Measure.map_apply_of_aemeasurable hX measurableSet_Ico, hlaw,
    withDensity_apply _ measurableSet_Ico]
  have he : (∫⁻ u in Ico ((y-x)/c) ((y+w-x)/c), g u) ≤ A * ENNReal.ofReal (w / c) := by
    calc
      _ ≤ ∫⁻ _u in Ico ((y-x)/c) ((y+w-x)/c), A :=
        lintegral_mono_ae (weight_bound hc hg hy hy')
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Ico, ← sub_div, show y+w-x-(y-x) = w by ring]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top) he).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by unfold w; positivity)]
  change A.toReal * (1 / (M : ℝ) / c) ≤ A.toReal / c / M
  exact le_of_eq (by ring)

/-- Variant allowing a real-valued majorant on each unit interval. -/
theorem exists_envelope_of_summable {B : ℤ → ℝ} (hX : AEMeasurable X μ)
    (hlaw : μ.map X = volume.withDensity g)
    (hg : ∀ i : ℤ, ∀ᵐ u ∂volume.restrict (Icc (i : ℝ) (i+1)), g u ≤ ENNReal.ofReal (B i))
    (hB : ∀ i, 0 ≤ B i) (hs : Summable B) (hc : 0 < c) :
    ∃ a : ℤ → ℝ, (∀ j, 0 ≤ a j) ∧ Summable a ∧ Envelope (fun ω => c * X ω) μ a := by
  refine exists_envelope_of_unit_bounds (b := fun i => ENNReal.ofReal (B i)) hX hlaw hg ?_ hc
  rw [← ENNReal.ofReal_tsum_of_nonneg hB hs]
  exact ENNReal.ofReal_lt_top

/-- The density hypothesis in terms of essential suprema, for an arbitrary
positive normalization factor. -/
theorem exists_envelope_of_density_scale (hX : AEMeasurable X μ)
    (hlaw : μ.map X = volume.withDensity g)
    (hs : (∑' j : ℤ, essSup g (volume.restrict (Icc (j : ℝ) (j+1)))) < ∞) (hc : 0 < c) :
    ∃ a : ℤ → ℝ, (∀ j, 0 ≤ a j) ∧ Summable a ∧ Envelope (fun ω => c * X ω) μ a :=
  exists_envelope_of_unit_bounds hX hlaw (fun _ => ENNReal.ae_le_essSup g) hs hc

theorem exists_envelope_of_density (hX : AEMeasurable X μ) (hlaw : μ.map X = volume.withDensity g)
    (hs : (∑' j : ℤ, essSup g (volume.restrict (Icc (j : ℝ) (j+1)))) < ∞) :
    ∃ a : ℤ → ℝ, (∀ j, 0 ≤ a j) ∧ Summable a ∧ Envelope X μ a := by
  simpa only [one_mul] using exists_envelope_of_density_scale hX hlaw hs zero_lt_one

end KiwiLean.P5a.FineBins
