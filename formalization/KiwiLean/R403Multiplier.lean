import KiwiLean.R403TwistedSpectrum

/-!
# R403: lifting the stationary multiplier formula

In the character convention exp(i ⟪t,y⟫), the Haar measure ρ absorbs
the 2π parameter change. Taking matrix coefficients on the plane and
using Fubini transfers the commutations with B_y and the twisted
translations to the original comparison field M.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M B T : E → H →L[ℂ] H} {ρ : Measure E} [ρ.IsAddHaarMeasure]

def wave (t y : E) : ℂ := Complex.exp (↑(inner ℝ t y) * Complex.I)

/-- The data used from equation (1), with y already rescaled by 2π. -/
structure StationaryFormula (ρ : Measure E) (M B T : E → H →L[ℂ] H) : Prop where
  isometry : ∀ y x, ‖T y x‖ = ‖x‖
  action : ∀ x, Continuous (fun y ↦ T y x)
  multiplier : Continuous B
  compact : HasCompactSupport B
  formula : ∀ t x, M t x = ∫ y, wave t y • B y (T y x) ∂ρ

namespace StationaryFormula

open Trace

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma norm_wave (t y : E) : ‖wave t y‖ = 1 := by simp [wave]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma wave_add (t x y : E) : wave (t + x) y = wave t y * wave x y := by
  simp [wave, inner_add_left, add_mul, Complex.exp_add]

variable (h : StationaryFormula ρ M B T)

include h in
omit [FiniteDimensional ℝ E] [CompleteSpace H] in
lemma integrable_action (t : E) (x : H) :
    Integrable (fun y ↦ wave t y • B y (T y x)) ρ := by
  have hc : Continuous (fun y ↦ wave t y • B y (T y x)) := by
    exact (show Continuous (wave t) by unfold wave; fun_prop).smul
      (h.multiplier.clm_apply (h.action x))
  refine hc.integrable_of_hasCompactSupport (h.compact.mono ?_)
  intro y hy
  by_contra hb
  have hz : B y = 0 := not_ne_iff.mp hb
  exact hy (by simp [hz])

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    (p : E) (t : L →L[ℝ] E)

include h in
omit [CompleteSpace H] in
lemma kernel_integrable (f g : Sections L H) :
    Integrable (Function.uncurry (fun s y ↦
      ⟪f s, wave (p + t s) y • B y (T y (g s))⟫)) ((volume : Measure L).prod ρ) := by
  let k (y : E) (s : L) := ⟪f s, wave (p + t s) y • B y (T y (g s))⟫
  have hc (s : L) : Continuous (fun y ↦ k y s) :=
    continuous_const.inner ((show Continuous (wave (p + t s)) by unfold wave; fun_prop).smul
      (h.multiplier.clm_apply (h.action (g s))))
  have hm (y : E) : Measurable (k y) := by
    have h₁ : StronglyMeasurable (fun s ↦ B y (T y (g s))) :=
      (B y).continuous.comp_stronglyMeasurable
        ((T y).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable g))
    have h₂ : Continuous (fun s ↦ wave (p + t s) y) := by unfold wave; fun_prop
    exact ((Lp.stronglyMeasurable f).inner (h₂.stronglyMeasurable.smul h₁)).measurable
  have hmeas := (measurable_uncurry_of_continuous_of_measurable (u := k) hc hm).comp measurable_swap
  have hfg : Integrable (fun s ↦ ‖f s‖ * ‖g s‖) :=
    (Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm
  have hb : Integrable (fun y ↦ ‖B y‖) ρ :=
    (h.multiplier.integrable_of_hasCompactSupport h.compact).norm
  refine (hfg.mul_prod hb).mono' hmeas.aestronglyMeasurable ?_
  refine Eventually.of_forall fun ⟨s,y⟩ ↦ ?_
  change ‖⟪f s, wave (p + t s) y • B y (T y (g s))⟫‖ ≤ ‖f s‖ * ‖g s‖ * ‖B y‖
  apply (norm_inner_le_norm _ _).trans
  rw [norm_smul, norm_wave, one_mul, mul_assoc, mul_comm ‖g s‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [h.isometry] using (B y).le_opNorm (T y (g s))

variable {N : EndSec L H} {Y Z : E → EndSec L H}

include h in
lemma plane_pairing (hn : Acts N (fun s ↦ M (p + t s)))
    (hy : ∀ y, Acts (Y y) (twistedTranslation t T y))
    (hz : ∀ y, Acts (Z y) (fun _ ↦ B y))
    (f g : Sections L H) :
    ⟪f, N g⟫ = ∫ y, wave p y * ⟪f, Z y (Y y g)⟫ ∂ρ := by
  rw [L2.inner_def]
  calc
    _ = ∫ s, ∫ y, ⟪f s, wave (p + t s) y • B y (T y (g s))⟫ ∂ρ := by
      apply integral_congr_ae
      filter_upwards [hn g] with s hs
      rw [hs, h.formula, integral_inner (h.integrable_action _ _)]
    _ = _ := by
      rw [integral_integral_swap (h.kernel_integrable p t f g)]
      apply integral_congr_ae
      refine Eventually.of_forall fun y ↦ ?_
      dsimp only
      rw [L2.inner_def, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hz y (Y y g), hy y g] with s h₁ h₂
      rw [wave_add]
      simp only [h₁, h₂, twistedTranslation, smul_apply, map_smul,
        inner_smul_right, mul_assoc, wave]

include h in
theorem commute_plane (hn : Acts N (fun s ↦ M (p + t s)))
    (hy : ∀ y, Acts (Y y) (twistedTranslation t T y))
    (hz : ∀ y, Acts (Z y) (fun _ ↦ B y))
    {X : EndSec L H} (hXY : ∀ y, Commute X (Y y)) (hXZ : ∀ y, Commute X (Z y)) :
    Commute X N := by
  apply ContinuousLinearMap.ext
  intro g
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  apply ext_inner_left ℂ
  intro f
  rw [← ContinuousLinearMap.adjoint_inner_left, h.plane_pairing p t hn hy hz,
    h.plane_pairing p t hn hy hz]
  apply integral_congr_ae
  refine Eventually.of_forall fun y ↦ ?_
  have he : X (Z y (Y y g)) = Z y (Y y (X g)) := by
    rw [← mul_apply_eq_comp, (hXZ y).eq, mul_apply_eq_comp, ← mul_apply_eq_comp X,
      (hXY y).eq, mul_apply_eq_comp]
  simp only [ContinuousLinearMap.adjoint_inner_left, he]

#print axioms plane_pairing
#print axioms commute_plane

end StationaryFormula
end KiwiLean.R403
