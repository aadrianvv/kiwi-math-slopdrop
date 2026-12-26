import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The occupation-density normalization at time one, tested on
closed intervals. Only continuity at the selected maximizer is
used for the lower bound on local averages. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

def occupation (f : ℝ → ℝ) (a b : ℝ) := {t ∈ Ico (0:ℝ) 1 | f t ∈ Icc a b}

structure Density (f L : ℝ → ℝ) : Prop where
  path : Continuous f
  cont : Continuous L
  mass : ∀ a b : ℝ, a ≤ b →
    volume.real (occupation f a b) = ∫ y in Icc a b, L y

lemma occupation_finite (f : ℝ → ℝ) (a b : ℝ) : volume (occupation f a b) ≠ ⊤ :=
  ne_of_lt ((measure_mono (show occupation f a b ⊆ Ico (0:ℝ) 1 from fun _ h => h.1)).trans_lt
    (by simp [Real.volume_Ico]))

namespace Density
variable {f L : ℝ → ℝ} (D : Density f L)
include D

lemma upper {a b M : ℝ} (l : a ≤ b) (h : ∀ y, L y ≤ M) :
    volume.real (occupation f a b) ≤ (b-a)*M := by
  rw [D.mass a b l]
  have H := setIntegral_mono_on (D.cont.integrableOn_Icc :
    IntegrableOn L (Icc a b) volume)
    (integrableOn_const (by simp [Real.volume_Icc] : volume (Icc a b) ≠ ⊤) (C := M))
    measurableSet_Icc (fun y _ => h y)
  simpa only [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le l] using H

lemma lower {a b M : ℝ} (l : a ≤ b) (h : ∀ y ∈ Icc a b, M ≤ L y) :
    (b-a)*M ≤ volume.real (occupation f a b) := by
  rw [D.mass a b l]
  have H := setIntegral_mono_on
    (integrableOn_const (by simp [Real.volume_Icc] : volume (Icc a b) ≠ ⊤) (C := M))
    (D.cont.integrableOn_Icc : IntegrableOn L (Icc a b) volume) measurableSet_Icc h
  simpa only [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le l] using H

lemma bounded : ∃ R : ℝ, ∀ t ∈ Ico (0:ℝ) 1, |f t| ≤ R := by
  obtain ⟨R,k⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image D.path.abs.continuousOn
  exact ⟨R,fun t h => k (mem_image_of_mem _ (Ico_subset_Icc_self h))⟩

lemma positive {M : ℝ} (h : ∀ y, L y ≤ M) : 0 < M := by
  obtain ⟨R,p⟩ := D.bounded
  have E : 0 ≤ R := (abs_nonneg _).trans (p 0 (by simp))
  have C : occupation f (-R) R = Ico (0:ℝ) 1 :=
    Set.Subset.antisymm (fun _ q => q.1) (fun _ q => ⟨q,abs_le.mp (p _ q)⟩)
  have H := D.upper (show -R ≤ R by linarith) h
  rw [C,Real.volume_real_Ico_of_le zero_le_one,sub_zero] at H
  exact pos_of_mul_pos_right (zero_lt_one.trans_le H) (by linarith)

end Density
end KiwiLean.S0009
