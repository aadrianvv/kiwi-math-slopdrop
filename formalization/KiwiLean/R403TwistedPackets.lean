import KiwiLean.R403PlaneFourier
import KiwiLean.R403PacketData
import KiwiLean.R403TwistAdjoint

/-! The Fourier-conjugated full-space packet multipliers commute with all
stationary fibre multipliers and intertwine inclusion and phase. -/

open Filter MeasureTheory SchwartzMap FourierTransform TopologicalSpace
open scoped ENNReal Real ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000

namespace KiwiLean.R403.Transfer.Action

open Trace

variable {E X L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {F : Submodule ℂ (Lp ℂ 2 μ)} [CompleteSpace F]
    {a : Action E μ} {v : F} {t : L →L[ℝ] E}

local notation "H" => Lp ℂ 2 μ
local notation "adj" => ContinuousLinearMap.adjoint

namespace PacketData

def twist (D : PacketData a F v t) (i : ℕ) : EndSec L H :=
  (Lp.fourierTransformₗᵢ L H).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    D.Z i ∘L (Lp.fourierTransformₗᵢ L H).toContinuousLinearEquiv.toContinuousLinearMap

lemma twist_apply (D : PacketData a F v t) (i : ℕ) (g : Sections L H) :
    D.twist i g = 𝓕⁻ (D.Z i (𝓕 g)) := rfl

theorem twist_inclusion (D : PacketData a F v t)
    {J : Sections L F →L[ℂ] Sections L H} (act : Acts J (fun _ => F.subtypeL))
    (i : ℕ) (f : Sections L F) :
    J (𝓕⁻ (D.R i f)) = D.twist i (J (𝓕⁻ f)) := by
  rw [twist_apply, fourier_const_lift act, fourier_fourierInv_eq,
    fourierInv_const_lift act, D.inclusion J act]

theorem twist_phase_adjoint (D : PacketData a F v t)
    (u : X → ℂ) (U : F →L[ℂ] H)
    (hU : ∀ f, ∀ᵐ ω ∂μ, U f ω = u ω * (f : H) ω)
    {V : Sections L F →L[ℂ] Sections L H} (hV : Acts V (fun _ => U))
    (i : ℕ) (g : Sections L H) :
    𝓕 (adj V (D.twist i g)) = D.R i (𝓕 (adj V g)) := by
  have act : Acts (adj V) (fun _ : L => adj U) := Acts.adjoint_of_const hV
  have law := fourier_const_lift act (D.twist i g)
  have fLaw := fourier_const_lift act g
  have zLaw := D.phase_adjoint u U hU V hV i (𝓕 g)
  calc
    _ = adj V (𝓕 (D.twist i g)) := law
    _ = adj V (D.Z i (𝓕 g)) := by rw [twist_apply,fourier_fourierInv_eq]
    _ = D.R i (adj V (𝓕 g)) := zLaw
    _ = _ := congrArg (D.R i) fLaw.symm

theorem twist_multiplier (D : PacketData a F v t)
    {B : H →L[ℂ] H} (k : X → ℂ) (hb : ∀ f, ∀ᵐ ω ∂μ, B f ω = k ω * f ω)
    {Q : EndSec L H} (hQ : Acts Q (fun _ => B)) (i : ℕ) : Commute (D.twist i) Q := by
  have fibre (x : L) (f : H) : D.M i x (B f) = B (D.M i x f) := by
    apply Lp.ext
    filter_upwards [D.mul i x (B f),D.mul i x f,hb f,hb (D.M i x f)] with ω hm hmf hf hbf
    rw [hm,hf,hbf,hmf]
    ring
  have pointwise (f : Sections L H) : D.Z i (Q f) = Q (D.Z i f) := by
    apply Lp.ext
    filter_upwards [D.lift i (Q f),D.lift i f,hQ f,hQ (D.Z i f)] with x hm hmf hf hbf
    rw [hm,hf,hbf,hmf,fibre]
  ext f : 1
  change D.twist i (Q f) = Q (D.twist i f)
  rw [twist_apply,twist_apply, fourier_const_lift hQ, pointwise, ← fourierInv_const_lift hQ]

theorem twist_translation_forward_family [CompleteSpace E] {l : L →L[ℝ] E} {I : Type*}
    (normal : I → E)
    (D : PacketData a F v ((2 * π) • l))
    (invariant : ∀ f : F, ∀ h : I, ∀ᵐ ω ∂μ, (f : H) (a.τ (normal h) ω) = (f : H) ω)
    (y : E) (residual : ∃ c : I, y - l (l.adjoint y) = normal c)
    {Y : EndSec L H} (hY : Acts Y (twistedTranslation l a.koopman y)) (i : ℕ) :
    Commute (D.twist i) Y := by
  let q : L := (2 * π)⁻¹ • l.adjoint y
  have shift : MeasurePreserving (fun x : L => x - q) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure L) (-q)
  obtain ⟨c,hc⟩ := residual
  have geom (x : L) : ((2 * π) • l) (x - q) + y = normal c + ((2 * π) • l) x := by
    have hq : (2 * π) • l q = l (l.adjoint y) := by
      dsimp only [q]
      rw [map_smul,smul_smul,mul_inv_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero),one_smul]
    simp only [smul_apply, map_sub,hq]
    rw [← hc]
    abel
  have fibre (x : L) (g : H) : D.M i x (a.koopman y g) =
      a.koopman y (D.M i (x - q) g) := by
    have tr (z : L) : ∀ᵐ ω ∂μ,
        (D.b i z : H) ω = (D.b i 0 : H) (a.τ (((2 * π) • l) z) ω) := by
      rw [D.translation]
      exact a.coe_koopman _ _
    have mp_y := (a.preserving y).quasiMeasurePreserving
    have mp_x := (a.preserving (((2 * π) • l) x)).quasiMeasurePreserving
    apply Lp.ext
    filter_upwards [D.mul i x (a.koopman y g), a.coe_koopman y g,
      a.coe_koopman y (D.M i (x-q) g), mp_y.ae_eq_comp (D.mul i (x-q) g),
      tr x, mp_y.ae_eq_comp (tr (x-q)), mp_x.ae_eq_comp (invariant (D.b i 0) c)]
      with ω hm hg hy hm' hb hb' hn
    dsimp only [Function.comp_apply] at hm' hb' hn
    rw [hm,hg,hy,hm',hb,hb',← a.add,geom,a.add,hn]
  ext g : 1
  apply (Lp.fourierTransformₗᵢ L H).injective
  change (𝓕 (D.twist i (Y g)) : Sections L H) = 𝓕 (Y (D.twist i g))
  rw [twist_apply,fourier_fourierInv_eq]
  apply Lp.ext
  filter_upwards [D.lift i (𝓕 (Y g)), fourier_twisted_lift l a.koopman y hY g,
    fourier_twisted_lift l a.koopman y hY (D.twist i g),
    shift.quasiMeasurePreserving.ae_eq_comp (D.lift i (𝓕 g))] with x hx hyg hyx hzp
  change (D.Z i (𝓕 g)) (x - q) = D.M i (x - q) ((𝓕 g : Sections L H) (x - q)) at hzp
  rw [hx,hyg,hyx,twist_apply,fourier_fourierInv_eq,hzp]
  exact fibre x ((𝓕 g : Sections L H) (x - q))

theorem twist_translation_forward [CompleteSpace E] {l : L →L[ℝ] E} {η : E}
    (D : PacketData a F v ((2 * π) • l))
    (invariant : ∀ f : F, ∀ h : ℝ, ∀ᵐ ω ∂μ, (f : H) (a.τ (h • η) ω) = (f : H) ω)
    (y : E) (residual : ∃ c : ℝ, y - l (l.adjoint y) = c • η)
    {Y : EndSec L H} (hY : Acts Y (twistedTranslation l a.koopman y)) (i : ℕ) :
    Commute (D.twist i) Y :=
  twist_translation_forward_family (fun h : ℝ => h • η) D invariant y residual hY i

theorem twist_translation_family [CompleteSpace E] {l : L →L[ℝ] E} {I : Type*}
    (normal : I → E) (D : PacketData a F v ((2 * π) • l))
    (invariant : ∀ f : F, ∀ h : I, ∀ᵐ ω ∂μ, (f : H) (a.τ (normal h) ω) = (f : H) ω)
    (y : E) (residual : ∀ y : E, ∃ c : I, y - l (l.adjoint y) = normal c)
    {Y : EndSec L H} (hY : Acts Y (twistedTranslation l a.koopman y)) (i : ℕ) :
    Commute (D.twist i) Y ∧ Commute (star (D.twist i)) Y :=
  a.twisted_commutation l (W := D.twist i)
    (fun z _Z hZ => twist_translation_forward_family normal D invariant z (residual z) hZ i) y Y hY

theorem twist_translation [CompleteSpace E] {l : L →L[ℝ] E} {η : E}
    (D : PacketData a F v ((2 * π) • l))
    (invariant : ∀ f : F, ∀ h : ℝ, ∀ᵐ ω ∂μ, (f : H) (a.τ (h • η) ω) = (f : H) ω)
    (y : E) (residual : ∀ y : E, ∃ c : ℝ, y - l (l.adjoint y) = c • η)
    {Y : EndSec L H} (hY : Acts Y (twistedTranslation l a.koopman y)) (i : ℕ) :
    Commute (D.twist i) Y ∧ Commute (star (D.twist i)) Y := by
  have h := a.twisted_commutation l (W := D.twist i)
    (fun z Z hZ => D.twist_translation_forward invariant z (residual z) hZ i) y Y hY
  exact h

end PacketData

#print axioms PacketData.twist_inclusion
#print axioms PacketData.twist_phase_adjoint
#print axioms PacketData.twist_multiplier
#print axioms PacketData.twist_translation

end KiwiLean.R403.Transfer.Action
