import KiwiLean.R406.BroadMonomial
import KiwiLean.R406.WideContradiction
import KiwiLean.R406.RightAngle

/-! Necessity in the three-ray theorem. The open gap is handled by the
folded continuants. For the larger angles the symmetrized profile would
have an inadmissible slope on the zero ray. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Scaling

namespace Transfer
namespace Across

variable {g : ℂ → ℂ} {a : ℝ} (S : Across g a)

lemma limiting_power : TendstoLocallyUniformlyOn (fun n z =>
    log ‖g (-(S.r n:ℂ)*Complex.exp z)‖ / S.L n +
    log ‖g (-(S.r n:ℂ)*Complex.exp (conj z))‖ / S.L n)
    (fun z => S.amplitude * exp (sectorOrder a*z.re) * cos (sectorOrder a*z.im))
    (S.u : Filter ℝ) (strip π) := by
  have K := S.lim.comp (fun z : ℂ => conj z) (fun _ hz => conj_mem hz)
    (by fun_prop)
  apply (S.lim.add K).congr_right
  intro z hz
  change (S.P z).re + (S.P (conj z)).re = _
  rw [←reflect_re,S.exact_mode hz,S.pure_re]

include S

theorem impossible : False := by
  apply wide_contradiction S.entire
    ((S.rad.eventually (eventually_gt_atTop 0)).filter_mono S.hu)
    (S.big.mono_left S.hu) _ S.limiting_power S.angle.rate S.rate_high S.amplitude_pos S.axis
  obtain ⟨K,kp,hK⟩ := S.bounded _ (exp_pos 1)
  refine ⟨K,kp,?_⟩
  filter_upwards [hK.filter_mono S.hu] with n hn
  intro z hz
  have H := hn z hz
  rw [mass,log_le_iff_le_exp (by positivity)] at H
  exact (le_add_of_nonneg_left zero_le_one).trans H

end Across
end Transfer

namespace ThreeRays
variable {g : ℂ → ℂ} {a : ℝ} (h : ThreeRays a g)
include h

theorem acute (ap : 0 < a) (al : a < π) : a < π/2 := by
  rcases lt_trichotomy a (π/2) with H|H|H
  · exact H
  · subst a
    exact (no_right_angle h).elim
  have fin := Schottky.finite_order ap al h.entire h.axis h.pair
  have p : Transfer.Broad a := ⟨H,al⟩
  have R : Transfer.Rays g a := ⟨p,h.entire,h.axis,h.many,h.pair,h.ones,
    wide_order h.entire h.axis h.pair p.wide fin⟩
  obtain ⟨M⟩ := R.main
  obtain ⟨S⟩ := M.across
  exact S.impossible.elim

theorem necessity (ap : 0 < a) (al : a < π) :
    a ≤ π/3 ∨ a = α := by
  rcases le_or_gt a (π/3) with H|H
  · exact Or.inl H
  exact Or.inr (h.exceptional ⟨H,h.acute ap al⟩).1

theorem classification (ap : 0 < a) (al : a < π) :
    a ≤ π/3 ∨ (a = α ∧ PositivePentagon g) := by
  rcases h.necessity ap al with H|H
  · exact Or.inl H
  subst a
  exact Or.inr ⟨rfl,h.at_pentagon⟩

#print axioms necessity
#print axioms classification
#print axioms unique
#print axioms origin

end ThreeRays
end KiwiLean.R406
