import AngularSlopeEquations
import ExactPositiveLogSlope
namespace KiwiLean.P3a
open Polynomial Filter
open scoped BigOperators Topology

/-- At every torsion angle the clamped negative radial log has asymptotic
lower bound −1/d. At angle one it converges to that value. -/
theorem angular_log_lower_and_anchor (A : Set ℕ) (H : ℂ→ℂ) (U : ℂ[X]) (T d : ℝ)
    (hT : 1≤T) (_hd : 0<d)
    (hnz : ∀ z, ‖z‖<1 → H z≠0)
    (hU : ∀ ζ, ¬IsNontorsionPoint ζ → U.eval ζ ≠ 0)
    (hF : ∀ z, ‖z‖<1 → evalAbsSeries (characteristicSeries A) z = U.eval z*H z)
    (hrad0 : ∀ r, 0≤r → r<1 → 0 < radialIndicator A r)
    (hrad : Tendsto (fun x : ℝ => Real.log (radialIndicator A (radialParameter x))/x)
      atTop (𝓝 (d⁻¹))) :
    (∀ ζ : ℂ, ‖ζ‖=1 → ¬IsNontorsionPoint ζ → ∀ ε>0,
      ∀ᶠ x in atTop, -d⁻¹-ε≤clampedAngularLog H ζ T x) ∧
    Tendsto (clampedAngularLog H 1 T) atTop (𝓝 (-d⁻¹)) := by
  have hUlim (ζ : ℂ) (hζt : ¬IsNontorsionPoint ζ) :
      Tendsto (fun x => Real.log ‖U.eval (radialPoint ζ x)‖/x) atTop (𝓝 0) := by
    have H := (U.continuous.continuousAt.tendsto.comp (radialPoint_tendsto ζ)).norm
    have Hlog : Tendsto (fun x => Real.log ‖U.eval (radialPoint ζ x)‖) atTop (𝓝 (Real.log ‖U.eval ζ‖)) :=
      (Real.continuousAt_log (norm_ne_zero_iff.mpr (hU ζ hζt))).tendsto.comp H
    exact Hlog.div_atTop tendsto_id
  have hUnz (ζ : ℂ) (hζt : ¬IsNontorsionPoint ζ) :
      ∀ᶠ x in atTop, U.eval (radialPoint ζ x) ≠ 0 :=
    (U.continuous.continuousAt.tendsto.comp (radialPoint_tendsto ζ)).eventually_ne (hU ζ hζt)
  have he (ζ : ℂ) (hζ : ‖ζ‖=1) (hζt : ¬IsNontorsionPoint ζ) :
      ∀ᶠ x in atTop,
        -Real.log (radialIndicator A (radialParameter x))/x +
          Real.log ‖U.eval (radialPoint ζ x)‖/x ≤ clampedAngularLog H ζ T x := by
    filter_upwards [hUnz ζ hζt,eventually_ge_atTop T] with x hx hxT
    have hx0 : 0<x := zero_lt_one.trans_le (hT.trans hxT)
    let z := radialPoint ζ x
    have hz : ‖z‖<1 := (radialPoint_norm hζ _).trans_lt (radialParameter_lt_one _)
    have Hbound := characteristic_norm_le_radial A hz
    rw [hF z hz,norm_mul,radialPoint_norm hζ] at Hbound
    have hu : 0<‖U.eval z‖ := norm_pos_iff.mpr hx
    have hh : 0<‖H z‖ := norm_pos_iff.mpr (hnz _ hz)
    have hlog := Real.log_le_log (mul_pos hu hh) Hbound
    rw [Real.log_mul hu.ne' hh.ne'] at hlog
    rw [clampedAngularLog,max_eq_left hxT,← add_div]
    exact (div_le_div_of_nonneg_right (by linarith : -Real.log (radialIndicator A (radialParameter x))+
      Real.log ‖U.eval z‖ ≤ -Real.log ‖H z‖) hx0.le)
  have haux (ζ : ℂ) (hζt : ¬IsNontorsionPoint ζ) :
      Tendsto (fun x => -Real.log (radialIndicator A (radialParameter x))/x +
        Real.log ‖U.eval (radialPoint ζ x)‖/x) atTop (𝓝 (-d⁻¹)) := by
    simpa only [neg_div,add_zero] using hrad.neg.add (hUlim ζ hζt)
  constructor
  · intro ζ hζ hζt ε hε
    have A := (tendsto_order.1 (haux ζ hζt)).1 (-d⁻¹-ε) (by linarith)
    exact (A.and (he ζ hζ hζt)).mono fun x hx => hx.1.le.trans hx.2
  · have hζt : ¬IsNontorsionPoint (1:ℂ) := fun h => h.2 1 Nat.one_pos (one_pow _)
    apply (haux 1 hζt).congr'
    filter_upwards [hUnz 1 hζt,eventually_ge_atTop T] with x hx hxT
    let z := radialPoint 1 x
    have hz : ‖z‖<1 := (radialPoint_norm norm_one _).trans_lt (radialParameter_lt_one _)
    have H := congrArg norm (hF z hz)
    have hR : ‖evalAbsSeries (characteristicSeries A) z‖ = radialIndicator A (radialParameter x) := by
      change ‖evalAbsSeries (characteristicSeries A) ((radialParameter x : ℂ)*1)‖ = _
      rw [mul_one,characteristic_at_real,Complex.norm_real,Real.norm_of_nonneg
        (hrad0 _ (radialParameter_pos x).le (radialParameter_lt_one x)).le]
    rw [hR,norm_mul] at H
    rw [clampedAngularLog,max_eq_left hxT,← add_div,H,
      Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr (hnz _ hz))]
    ring

#print axioms angular_log_lower_and_anchor
end KiwiLean.P3a
