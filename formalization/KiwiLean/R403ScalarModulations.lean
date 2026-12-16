import KiwiLean.R403PlaneFourier
import KiwiLean.R403CharacterSpan

/-! # Character modulations and local operators between two section spaces

A section map intertwines Schwartz multipliers iff it intertwines
character modulations. We pass through the pointwise weak identity for
the map and its adjoint. Fourier inversion is needed only for a Schwartz
function, against an integrable scalar pairing.
-/

set_option autoImplicit false

open Set Filter MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal Real ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Trace

local notation "adj" => ContinuousLinearMap.adjoint

variable {L F H : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 1000000 in
private theorem schwartz_wave_integral (φ : 𝓢(L,ℂ)) {f : L → ℂ} (hf : Integrable f) :
    (∫ x, φ x • f x) = ∫ y, 𝓕 φ y * (∫ x, Joint.chi ((2 * π) • y) x * f x) := by
  let k := fun x y : L => Joint.chi ((2 * π) • y) x * (f x * 𝓕 φ y)
  have hc : Continuous (fun z : L × L => Joint.chi ((2 * π) • z.2) z.1) := by
    unfold Joint.chi
    fun_prop
  have hi : Integrable (Function.uncurry k) (volume.prod volume) :=
    (hf.mul_prod (𝓕 φ).integrable).bdd_mul hc.aestronglyMeasurable
      (Eventually.of_forall fun z => (Joint.chi_norm _ _).le)
  calc
    _ = ∫ x, ∫ y, k x y := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      dsimp only
      have he : (𝓕⁻ (𝓕 φ : 𝓢(L,ℂ)) : 𝓢(L,ℂ)) = φ := fourierInv_fourier_eq _
      rw [← he, SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
        smul_eq_mul, ← integral_mul_const]
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      dsimp only [k,Joint.chi]
      rw [smul_eq_mul,inner_smul_right, real_inner_comm y x]
      ring
    _ = ∫ y, ∫ x, k x y := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      dsimp only
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by dsimp only [k]; ring

def Modulates (S : EndSec L H) (y : L) : Prop :=
  ∀ g, ∀ᵐ s, S g s = Joint.chi y s • g s

omit [CompleteSpace H] in
theorem modulates_exists (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (y : L) : ∃ S : EndSec L H, Modulates S y := by
  let W (s : L) := Joint.chi y s • (1 : H →L[ℂ] H)
  have hm (f : Sections L H) : AEStronglyMeasurable (fun s => W s (f s)) :=
    (show Continuous (Joint.chi y) by unfold Joint.chi; fun_prop).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f)
  have hb : ∀ᵐ s, ∀ x, ‖W s x‖ ≤ 1 * ‖x‖ := by
    refine Eventually.of_forall fun s x => ?_
    change ‖Joint.chi y s • x‖ ≤ _
    rw [norm_smul,Joint.chi_norm]
  exact Acts.lift hm hb

omit [CompleteSpace F] [CompleteSpace H] in
theorem Acts.modulate {J : Sections L F →L[ℂ] Sections L H} {j : L → F →L[ℂ] H}
    (hj : Acts J j) {s : EndSec L F} {x : EndSec L H} {y : L}
    (hs : Modulates s y) (hx : Modulates x y) (f : Sections L F) :
    x (J f) = J (s f) := by
  apply Lp.ext
  filter_upwards [hj f, hx (J f), hj (s f), hs f] with z h₁ h₂ h₃ h₄
  rw [h₂,h₁,h₃,h₄,map_smul]

def WeakLocal (A : Sections L F →L[ℂ] Sections L H) : Prop :=
  ∀ f g, ∀ᵐ x, ⟪adj A g x, f x⟫ = ⟪g x,A f x⟫

namespace WeakLocal

variable {A : Sections L F →L[ℂ] Sections L H}

theorem adjoint (h : WeakLocal A) : WeakLocal (adj A) := by
  intro g f
  rw [ContinuousLinearMap.adjoint_adjoint]
  filter_upwards [h f g] with x hx
  rw [← inner_conj_symm,← hx,inner_conj_symm]

theorem pointwise (h : WeakLocal A) {Z : EndSec L F} {Y : EndSec L H} {u : L → ℂ}
    (hz : ∀ f, ∀ᵐ x, Z f x = u x • f x) (hy : ∀ g, ∀ᵐ x, Y g x = u x • g x)
    (f : Sections L F) : A (Z f) = Y (A f) := by
  apply ext_inner_left ℂ
  intro g
  rw [← ContinuousLinearMap.adjoint_inner_left,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h f g,hz f,hy (A f)] with x he h₁ h₂
  rw [h₁,h₂,inner_smul_right,inner_smul_right,he]

private theorem pairing {Z : EndSec L F} {Y : EndSec L H} {u : L → ℂ}
    (hz : ∀ f, ∀ᵐ x, Z f x = u x • f x) (hy : ∀ g, ∀ᵐ x, Y g x = u x • g x)
    (h : ∀ f, A (Z f) = Y (A f)) (f : Sections L F) (g : Sections L H) :
    (∫ x, u x • ⟪adj A g x, f x⟫) = ∫ x, u x • ⟪g x,A f x⟫ := by
  calc
    _ = ⟪adj A g,Z f⟫ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hz f] with x he
      rw [he,inner_smul_right, smul_eq_mul]
    _ = ⟪g,Y (A f)⟫ := by rw [ContinuousLinearMap.adjoint_inner_left,h]
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hy (A f)] with x he
      rw [he,inner_smul_right, smul_eq_mul]

theorem of_scalar (h : ∀ {Z : EndSec L F} {Y : EndSec L H} {φ : 𝓢(L,ℂ)},
    Scalar Z φ → Scalar Y φ → ∀ f, A (Z f) = Y (A f)) : WeakLocal A := by
  intro f g
  apply schwartz_ext (L2.integrable_inner (adj A g) f).locallyIntegrable
    (L2.integrable_inner g (A f)).locallyIntegrable
  intro φ _
  obtain ⟨Z,hz⟩ := scalar_exists F φ
  obtain ⟨Y,hy⟩ := scalar_exists H φ
  exact pairing hz hy (h hz hy) f g

theorem of_modulations (h : ∀ y, ∀ {Z : EndSec L F} {Y : EndSec L H},
    Modulates Z y → Modulates Y y → ∀ f, A (Z f) = Y (A f)) : WeakLocal A := by
  intro f g
  have h₁ := L2.integrable_inner (𝕜 := ℂ) (adj A g) f
  have h₂ := L2.integrable_inner (𝕜 := ℂ) g (A f)
  apply schwartz_ext h₁.locallyIntegrable h₂.locallyIntegrable
  intro φ _
  rw [schwartz_wave_integral φ h₁,schwartz_wave_integral φ h₂]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  obtain ⟨Z,hz⟩ := modulates_exists F ((2 * π) • y)
  obtain ⟨Y,hy⟩ := modulates_exists H ((2 * π) • y)
  exact congrArg (fun z => 𝓕 φ y * z) (pairing hz hy (h _ hz hy) f g)

end WeakLocal
end KiwiLean.R403.Trace
