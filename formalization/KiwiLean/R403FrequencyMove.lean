import KiwiLean.R403PacketTests

/-! # The common normalizer of the paired twists

Modulation in physical coordinates acts by the same shift of the
frequency variable in both section spaces. Constant fibre inclusions
and their adjoints commute with these shifts.
-/

set_option autoImplicit false

open Set Filter MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal Real ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Trace

variable {L F H : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma freq_preserving (q : L) : MeasurePreserving (fun x : L => x - q) volume volume := by
  simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure L) (-q)

def freqMove (q : L) : EndSec L H :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : L => x - q) (freq_preserving q)).toContinuousLinearMap

omit [CompleteSpace H] in
lemma freqMove_ae (q : L) (f : Sections L H) :
    ∀ᵐ x, freqMove q f x = f (x - q) := Lp.coeFn_compMeasurePreserving f (freq_preserving q)

omit [CompleteSpace H] in
lemma freqMove_cancel (q : L) (f : Sections L H) :
    freqMove (-q) (freqMove q f) = f := by
  apply Lp.ext
  filter_upwards [freqMove_ae (-q) (freqMove q f),
    (freq_preserving (-q)).quasiMeasurePreserving.ae (freqMove_ae q f)] with x he hh
  rw [he,hh,sub_neg_eq_add,add_sub_cancel_right]

omit [CompleteSpace F] [CompleteSpace H] in
lemma Acts.move {K : Sections L F →L[ℂ] Sections L H} {j : F →L[ℂ] H}
    (hk : Acts K (fun _ => j)) (q : L) (f : Sections L F) :
    K (freqMove q f) = freqMove q (K f) := by
  apply Lp.ext
  filter_upwards [freqMove_ae q f,freqMove_ae q (K f),hk (freqMove q f),
    (freq_preserving q).quasiMeasurePreserving.ae (hk f)] with x h₁ h₂ h₃ h₄
  rw [h₂,h₄,h₃,h₁]

lemma Modulates.fourier {y : L} {Y : EndSec L H} (hy : Modulates Y y)
    (f : Sections L H) : 𝓕 (Y f) = freqMove ((2 * π)⁻¹ • y) (𝓕 f) := by
  have he := fourier_twisted_lift (ContinuousLinearMap.id ℝ L) (fun _ => 1) y
    (Y := Y) hy f
  apply Lp.ext
  filter_upwards [he,freqMove_ae ((2 * π)⁻¹ • y) (𝓕 f)] with x h₁ h₂
  rw [h₁,h₂,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.id_apply,one_apply_eq_self]

lemma Modulates.normalize {y : L} {Y : EndSec L H} (hy : Modulates Y y)
    (R : EndSec L H) :
    let q := (2 * π)⁻¹ • y
    Y * physical R = physical (freqMove q * R * freqMove (-q)) * Y := by
  dsimp only
  ext1 f
  apply (Lp.fourierTransformₗᵢ L H).injective
  change 𝓕 (Y (physical R f)) = 𝓕 (physical _ (Y f))
  rw [hy.fourier,physical_apply,physical_apply,fourier_fourierInv_eq,fourier_fourierInv_eq,
    mul_apply_eq_comp,mul_apply_eq_comp,hy.fourier,freqMove_cancel]

end KiwiLean.R403.Trace
