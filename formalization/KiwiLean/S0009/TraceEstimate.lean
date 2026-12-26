import KiwiLean.S0009.TraceLaw

/-! Compare event probabilities by integrating finite-word sections.
The constants can be on either side of the estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter MeasureTheory
open scoped Topology
open scoped ENNReal

lemma scale_ennreal {a b : ℝ≥0∞} (af : a ≠ ∞) (bf : b ≠ ∞) {r s : ℝ}
    (rn : 0 ≤ r) (sn : 0 ≤ s) :
    r*a.toReal ≤ s*b.toReal ↔ ENNReal.ofReal r*a ≤ ENNReal.ofReal s*b := by
  rw [←ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top af)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top bf)]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal rn,ENNReal.toReal_ofReal sn]

lemma slice_left {μ ν : Measure Word} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A B : Set (Word × Word)} {r s : ℝ} (rn : 0 ≤ r) (sn : 0 ≤ s)
    (h : ∀ᵐ u ∂μ, r*ν.real {v | (u,v) ∈ A} ≤ s*ν.real {v | (u,v) ∈ B}) :
    r*(μ.prod ν).real A ≤ s*(μ.prod ν).real B := by
  unfold Measure.real
  rw [scale_ennreal (measure_ne_top _ _) (measure_ne_top _ _) rn sn,
    Measure.prod_apply (pair_meas _),Measure.prod_apply (pair_meas _),
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [h] with u hu
  exact (scale_ennreal (measure_ne_top ν _) (measure_ne_top ν _) rn sn).mp hu

lemma slice_right {μ κ ν : Measure Word} [IsFiniteMeasure μ] [IsFiniteMeasure κ] [IsFiniteMeasure ν]
    {A B : Set (Word × Word)} {r s : ℝ} (rn : 0 ≤ r) (sn : 0 ≤ s)
    (h : ∀ᵐ v ∂ν, r*μ.real {u | (u,v) ∈ A} ≤ s*κ.real {u | (u,v) ∈ B}) :
    r*(μ.prod ν).real A ≤ s*(κ.prod ν).real B := by
  unfold Measure.real
  rw [scale_ennreal (measure_ne_top _ _) (measure_ne_top _ _) rn sn,
    Measure.prod_apply_symm (pair_meas _),Measure.prod_apply_symm (pair_meas _),
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [h] with v hv
  exact (scale_ennreal (measure_ne_top μ _) (measure_ne_top κ _) rn sn).mp hv

namespace Tilt
variable (V : Tilt)

lemma pass_ae (n : ℕ) : ∀ᵐ w ∂V.through n, w ∈ pass n :=
  ae_restrict_mem (word_meas _)

lemma through_mono {n : ℕ} {A B : Set Word} (h : ∀ w ∈ pass n, w ∈ A → w ∈ B) :
    (V.through n).real A ≤ (V.through n).real B := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [V.pass_ae n] with w hw
  exact h w hw

def Smooth (k : ℕ) (u : ℝ) : Prop := ∀ n : ℕ, (V.through k).real (duration n) ≤ u

lemma smooth_nn {k : ℕ} {u : ℝ} (s : V.Smooth k u) : 0 ≤ u :=
  measureReal_nonneg.trans (s 0)

lemma smooth_right {a b : ℕ} {u : ℝ} (s : V.Smooth b u) {W : Set Word} {n : ℕ}
    (d : W ⊆ duration n) {A : Set Word}
    (h : ∀ v ∈ pass a, ∀ w ∈ pass b, v++w ∈ W → v ∈ A) :
    (V.through (a+b)).real W ≤ u*(V.through a).real A := by
  have B : (V.through a).real A =
      ((V.through a).prod (V.through b)).real (A ×ˢ univ) := by
    rw [measureReal_prod_prod,probReal_univ,mul_one]
  rw [V.split_at_real,B,←one_mul (((V.through a).prod _).real _)]
  apply slice_left zero_le_one (V.smooth_nn s)
  filter_upwards [V.pass_ae a] with v hv
  rw [one_mul]
  by_cases q : v ∈ A
  · simp only [mem_prod,mem_univ,and_true,q,ofPred_true,probReal_univ,mul_one]
    apply le_trans _ (s (n-v.length))
    refine measureReal_mono ?_
    intro w hw
    have H : (v++w).length = n := d hw
    change w.length = _
    rw [List.length_append] at H
    omega
  apply le_trans _ (mul_nonneg (V.smooth_nn s) measureReal_nonneg)
  rw [←measureReal_empty (μ := V.through b)]
  exact V.through_mono fun w hw g => (q (h v hv w hw g)).elim

lemma smooth_left {a b : ℕ} {u : ℝ} (s : V.Smooth a u) {W : Set Word} {n : ℕ}
    (d : W ⊆ duration n) {A : Set Word}
    (h : ∀ v ∈ pass a, ∀ w ∈ pass b, v++w ∈ W → w ∈ A) :
    (V.through (a+b)).real W ≤ u*(V.through b).real A := by
  have B : (V.through b).real A =
      ((V.through a).prod (V.through b)).real (univ ×ˢ A) := by
    rw [measureReal_prod_prod,probReal_univ,one_mul]
  rw [V.split_at_real,B,←one_mul (((V.through a).prod _).real _)]
  apply slice_right zero_le_one (V.smooth_nn s)
  filter_upwards [V.pass_ae b] with v hv
  rw [one_mul]
  by_cases q : v ∈ A
  · simp only [mem_prod,mem_univ,true_and,q,ofPred_true,probReal_univ,mul_one]
    apply le_trans _ (s (n-v.length))
    refine measureReal_mono ?_
    intro w hw
    have H : (w++v).length = n := d hw
    change w.length = _
    rw [List.length_append] at H
    omega
  apply le_trans _ (mul_nonneg (V.smooth_nn s) measureReal_nonneg)
  rw [←measureReal_empty (μ := V.through a)]
  exact V.through_mono fun w hw g => (q (h w hw v hv g)).elim

end Tilt
end KiwiLean.S0009
