import KiwiLean.P5e.BonusTrials
import KiwiLean.P5e.BonusTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The reward itself need not have finite mean. Independence is used
only between the unused first third and the bonus in the last two
thirds, never between the special trials and their own rewards. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory ProbabilityTheory Set
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {X : ℕ → Ω → E} {k : ℕ} {a b H L D : ℝ} {U V : Set E}

def reward (X : ℕ → Ω → E) (F : (Fin k → E) → ℝ) (s : ℕ) (ω : Ω) : ℝ :=
  F (gather X s k ω)

def clipped (X : ℕ → Ω → E) (F : (Fin k → E) → ℝ) (H : ℝ) (s : ℕ) (ω : Ω) : ℝ :=
  min (reward X F s ω) H

def meanClip (μ : Measure Ω) (X : ℕ → Ω → E) (F : (Fin k → E) → ℝ) (H : ℝ) :=
  ∫ ω, clipped X F H 0 ω ∂μ

def normalized (μ : Measure Ω) (X : ℕ → Ω → E) (F : (Fin k → E) → ℝ) (H : ℝ) :=
  meanClip μ X F H / H

variable {F : (Fin k → E) → ℝ} {G : Ω → ℝ}

namespace Pieces

theorem reserve_integral (P : Pieces μ X) (k : ℕ) (hU : MeasurableSet U)
    (hV : MeasurableSet V) {f : (Fin k → E) → ℝ} (hf : Measurable f) :
    (∫ ω, (bonus X k U V).indicator (f ∘ gather X 0 k) ω ∂μ) =
      (∫ ω, f (gather X 0 k ω) ∂μ) * μ.real (bonus X k U V) := by
  let B := bonus X k U V
  let W := (pool k U) ×ˢ (pool k V)
  have hW : MeasurableSet W := (pool_meas k hU).prod (pool_meas k hV)
  have hB := P.bonus_meas k hU hV
  have hm := hf.comp (P.gather_meas 0 k)
  have hi : IndepFun (f ∘ gather X 0 k) (B.indicator (fun _ ↦ (1:ℝ))) μ :=
    (P.reserve_indep k).comp hf (measurable_const.indicator hW)
  calc
    _ = ∫ ω, (f ∘ gather X 0 k) ω * B.indicator (fun _ ↦ (1:ℝ)) ω ∂μ := by
      apply integral_congr_ae
      refine ae_of_all _ fun ω ↦ ?_
      change B.indicator _ ω = _
      by_cases h : ω ∈ B <;> simp [h]
    _ = _ := by
      rw [hi.integral_fun_mul_eq_mul_integral hm.aestronglyMeasurable
        (measurable_const.indicator hB).aestronglyMeasurable,
        integral_indicator_const 1 hB,smul_eq_mul,mul_one]
      rfl

theorem mean_shift (P : Pieces μ X) (hF : Measurable F) (s : ℕ) (H : ℝ) :
    (∫ ω, clipped X F H s ω ∂μ) = meanClip μ X F H :=
  ((P.gather_same s 0 k).comp (hF.min (measurable_const (a := H)))).integral_eq

theorem reserve_deficit (P : Pieces μ X) (hF : Measurable F) (h0 : ∀ w, 0 ≤ F w)
    (hH : 0 < H) (hU : MeasurableSet U) (hV : MeasurableSet V) :
    (∫ ω, (bonus X k U V).indicator (fun z ↦ H - clipped X F H 0 z) ω ∂μ) =
      (H-meanClip μ X F H) * μ.real (bonus X k U V) := by
  have : IsProbabilityMeasure μ := P.indep.isProbabilityMeasure
  have hi : Integrable (clipped X F H 0) μ := integrable_clip hH.le
    (hF.comp (P.gather_meas 0 k)) (ae_of_all _ fun _ ↦ h0 _)
  have he := P.reserve_integral k hU hV
    (f := fun z ↦ H - min (F z) H) (measurable_const.sub (hF.min measurable_const))
  refine he.trans ?_
  change (∫ ω, H - clipped X F H 0 ω ∂μ) * _ = _
  rw [integral_sub (integrable_const H) hi,integral_const,probReal_univ,one_smul]
  rfl

/-- Here L is the new clipping level: between three and four times
the old one. Concatenation and insertion are only required a.s. -/
theorem three_gain (P : Pieces μ X) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hu : a / (k:ℝ) ≤ μ.real (X 0 ⁻¹' U)) (hv : b / (k:ℝ) ≤ μ.real (X 0 ⁻¹' V))
    (hF : Measurable F) (h0 : ∀ w, 0 ≤ F w) (hG : Measurable G)
    (hH : 0 < H) (hL : 3*H ≤ L) (hL' : L ≤ 4*H)
    (hcat : ∀ᵐ ω ∂μ, reward X F 0 ω + reward X F k ω + reward X F (2*k) ω ≤ G ω)
    (hwin : ∀ᵐ ω ∂μ, ω ∈ bonus X k U V → 4*H ≤ G ω) :
    3*meanClip μ X F H + gain a b * (H-meanClip μ X F H) ≤
      ∫ ω, min (G ω) L ∂μ := by
  have : IsProbabilityMeasure μ := P.indep.isProbabilityMeasure
  let Z := clipped X F H
  let B := bonus X k U V
  let T := B.indicator (fun z ↦ H - Z 0 z)
  have hZ (s : ℕ) : Integrable (Z s) μ := integrable_clip hH.le
    (hF.comp (P.gather_meas s k)) (ae_of_all _ fun _ ↦ h0 _)
  have hT : Integrable T μ :=
    ((integrable_const H).sub (hZ 0)).indicator (P.bonus_meas k hU hV)
  have hG₀ : ∀ᵐ ω ∂μ, 0 ≤ G ω := by
    filter_upwards [hcat] with ω hw
    exact (add_nonneg (add_nonneg (h0 _) (h0 _)) (h0 _)).trans hw
  have hL₀ : 0 ≤ L := (by positivity : 0 ≤ 3*H).trans hL
  have hstep : ∀ᵐ ω ∂μ, Z 0 ω + Z k ω + Z (2*k) ω + T ω ≤ min (G ω) L := by
    filter_upwards [hcat,hwin] with ω hcat' hwin'
    have hbound (s : ℕ) : Z s ω ≤ H := min_le_right _ _
    have hlim (s : ℕ) : Z s ω ≤ reward X F s ω := min_le_left _ _
    unfold T
    by_cases hw : ω ∈ B
    · rw [indicator_of_mem hw,min_eq_right (hL'.trans (hwin' hw))]
      linarith only [hbound k,hbound (2*k),hL]
    rw [indicator_of_notMem hw,add_zero]
    exact le_min ((add_le_add (add_le_add (hlim 0) (hlim k)) (hlim (2*k))).trans hcat')
      (by linarith only [hbound 0,hbound k,hbound (2*k),hL])
  have ht := integral_mono_ae ((((hZ 0).add (hZ k)).add (hZ (2*k))).add hT)
    (integrable_clip hL₀ hG hG₀) hstep
  rw [integral_add' (((hZ 0).add (hZ k)).add (hZ (2*k))) hT,
    integral_add' ((hZ 0).add (hZ k)) (hZ (2*k)),integral_add' (hZ 0) (hZ k)] at ht
  have hE (s : ℕ) : (∫ ω, Z s ω ∂μ) = meanClip μ X F H := P.mean_shift hF s H
  have hE' : (∫ ω, T ω ∂μ) = (H-meanClip μ X F H) * μ.real B :=
    P.reserve_deficit hF h0 hH hU hV
  rw [hE,hE,hE,hE'] at ht
  have hpos : 0 ≤ H-meanClip μ X F H := by
    have hh := integral_mono (hZ 0) (integrable_const H) (fun _ ↦ min_le_right _ _)
    rw [hE,integral_const,probReal_univ,one_smul] at hh
    exact sub_nonneg.mpr hh
  have hgain : gain a b ≤ μ.real B := P.bonus_lower hk ha hb hU hV hu hv
  linarith only [ht,mul_le_mul_of_nonneg_right hgain hpos]

theorem normalized_step (P : Pieces μ X) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hu : a / (k:ℝ) ≤ μ.real (X 0 ⁻¹' U)) (hv : b / (k:ℝ) ≤ μ.real (X 0 ⁻¹' V))
    (hF : Measurable F) (h0 : ∀ w, 0 ≤ F w)
    {Q : (Fin (3*k) → E) → ℝ} (hQ : Measurable Q)
    (hH : 0 < H) (hD : 3 ≤ D) (hD' : D ≤ 4)
    (hcat : ∀ᵐ ω ∂μ, reward X F 0 ω + reward X F k ω + reward X F (2*k) ω ≤ reward X Q 0 ω)
    (hwin : ∀ᵐ ω ∂μ, ω ∈ bonus X k U V → 4*H ≤ reward X Q 0 ω) :
    (3*normalized μ X F H + gain a b * (1-normalized μ X F H))/D ≤
      normalized μ X Q (D*H) := by
  have hd : 0 < D := by linarith
  have h := P.three_gain hk ha hb hU hV hu hv hF h0
    (hQ.comp (P.gather_meas 0 (3*k))) hH
    (mul_le_mul_of_nonneg_right hD hH.le) (mul_le_mul_of_nonneg_right hD' hH.le) hcat hwin
  unfold normalized
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h (by positivity : 0 ≤ D*H))
  field_simp

#print axioms reserve_integral
#print axioms three_gain
#print axioms normalized_step
end Pieces
end
end KiwiLean.P5e.Bonus