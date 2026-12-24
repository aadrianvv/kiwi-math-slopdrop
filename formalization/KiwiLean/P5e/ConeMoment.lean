import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! Compact survivor extraction from an endpoint density bound and
a single dyadic second-moment recursion. This avoids any appeal to a
conditional limit law or a dyadic large-increment summation. -/
namespace KiwiLean.P5e.Cone
open MeasureTheory Real Set
open scoped ENNReal
noncomputable section

/-- Apply with q = 1 - p/2 and F(t) the unnormalized second moment
of B(t) on survival. Conditioning at t gives F(2t) ≤ F(t)+d*t*S(t). -/
theorem dyadic_moment {q C : ℝ} (hq : 0 < q) (hc : 0 < C) (F : ℝ → ℝ)
    (hb : ∀ t, 1 ≤ t → t ≤ 2 → F t ≤ C)
    (hr : ∀ t, 1 ≤ t → F (2*t) ≤ F t + C*t^q) :
    ∃ D > (0:ℝ), ∀ t, 1 ≤ t → F t ≤ D*t^q := by
  have he : 0 < (2:ℝ)^q-1 := sub_pos.mpr (one_lt_rpow (by norm_num) hq)
  let D := C + C/((2:ℝ)^q-1)
  have hd : 0 < D := by unfold D; positivity
  have hl : C ≤ D := le_add_of_nonneg_right (by positivity)
  have hh : D+C ≤ D*2^q := by
    have hu := mul_le_mul_of_nonneg_right
      (show C/((2:ℝ)^q-1) ≤ D from le_add_of_nonneg_left hc.le) he.le
    rw [div_mul_cancel₀ _ he.ne'] at hu
    linarith only [hu]
  refine ⟨D,hd,?_⟩
  suffices hi : ∀ n : ℕ, ∀ t : ℝ, 1 ≤ t → t ≤ n → F t ≤ D*t^q by
    intro t ht
    obtain ⟨n,hn⟩ := exists_nat_gt t
    exact hi n t ht hn.le
  intro n
  induction n with
  | zero => intro t ht hn; norm_num at hn; linarith
  | succ n ih =>
    intro t ht hn
    by_cases h : t ≤ 2
    · exact (hb t ht h).trans (hl.trans (le_mul_of_one_le_right hd.le (one_le_rpow ht hq.le)))
    have hp : 1 ≤ t/2 := by linarith
    have hw : t/2 ≤ n := by rw [Nat.cast_succ] at hn; linarith
    have hk := add_le_add (ih _ hp hw) (le_refl (C*(t/2)^q))
    calc
      F t = F (2*(t/2)) := by ring_nf
      _ ≤ F (t/2)+C*(t/2)^q := hr _ hp
      _ ≤ D*(t/2)^q+C*(t/2)^q := hk
      _ = (D+C)*(t/2)^q := by ring
      _ ≤ D*2^q*(t/2)^q := mul_le_mul_of_nonneg_right hh
        (rpow_nonneg (by linarith) _)
      _ = D*t^q := by rw [mul_assoc,← mul_rpow (by norm_num) (by linarith),
        show 2*(t/2) = t by ring]

/-- Uniform compactness for a family of finite measures. After restricting
to a bounded part A of the exterior and multiplying the survivor measures
by t^(p/2), the hypotheses are a mass lower bound and a common density cap. -/
theorem compact_mass {E ι : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ν : Measure E}
    [Measure.InnerRegularCompactLTTop ν] (μ : ι → Measure E)
    [∀ i, IsFiniteMeasure (μ i)] {A : Set E} (ha : MeasurableSet A) (hf : ν A ≠ ∞)
    {c D : ℝ} (hc : 0 < c) (hd : 0 < D) (hl : ∀ i, c ≤ (μ i).real A)
    (hu : ∀ i, ∀ S ⊆ A, MeasurableSet S → (μ i).real S ≤ D * ν.real S) :
    ∃ K ⊆ A, IsCompact K ∧ ∀ i, c/2 ≤ (μ i).real K := by
  obtain ⟨K,hK,hk,hm⟩ := ha.exists_isCompact_sdiff_lt hf
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < c/2/D)).ne'
  have he : ν.real (A \ K) ≤ c/2/D :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm.le).trans_eq (ENNReal.toReal_ofReal (by positivity))
  refine ⟨K,hK,hk,fun i ↦ ?_⟩
  have hn := (hu i _ sdiff_subset (ha.diff hk.measurableSet)).trans
    (mul_le_mul_of_nonneg_left he hd.le)
  rw [measureReal_sdiff hK hk.measurableSet,mul_div_cancel₀ _ hd.ne'] at hn
  linarith only [hl i,hn]

#print axioms dyadic_moment
#print axioms compact_mass
end
end KiwiLean.P5e.Cone