import KiwiLean.R406.VorosArc
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The actual arctangent phases obey both linear bounds needed for finite compactness. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


theorem arc_cont {θ : ℝ} (p : 0 < sin θ) : Continuous (arc θ) :=
  continuous_iff_continuousAt.mpr fun x => (arc_deriv p x).continuousAt

def arcKernel {θ : ℝ} (p : 0 < sin θ) : Kernel (arc θ) where
  cont := arc_cont p
  strict := arc_strict p
  zero := arc_zero θ
  half := arc_half p
  ceiling t := by
    unfold arc
    linarith [arctan_lt_pi_div_two ((t-cos θ)/sin θ),arctan_lt_pi_div_two (cos θ/sin θ)]
  c := sin θ / 4
  C := 1 / sin θ
  cp := by positivity
  Cp := by positivity
  lower := by
    intro t ht h
    rcases ht.eq_or_lt with e|e
    · rw [←e,arc_zero,mul_zero]
    obtain ⟨x,hx,q⟩ := exists_hasDerivAt_eq_slope (arc θ)
      (fun v => sin θ / (1 - 2*cos θ*v + v^2)) e (arc_cont p).continuousOn
      (fun v _ => arc_deriv p v)
    rw [arc_zero,sub_zero,sub_zero] at q
    apply (le_div_iff₀ e).mp
    rw [←q]
    apply div_le_div_of_nonneg_left p.le (arc_pos p x)
    nlinarith [hx.1,hx.2,neg_one_le_cos θ]
  upper := by
    intro t h
    have q := arc_norm p t
    rw [norm_eq_abs,abs_of_nonneg h] at q
    exact (le_abs_self _).trans q

end Voros
end KiwiLean.R406
