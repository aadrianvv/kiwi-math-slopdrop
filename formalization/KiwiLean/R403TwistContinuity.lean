import KiwiLean.R403NormalPacketTrace

/-!
# R403 Part II: continuity on bounded probes for arbitrary twists

An L²-dense sequence of bounded coefficients need not be uniformly
bounded. The associated twisted multipliers nevertheless converge on
fixed bounded elementary tensors, as do their adjoints.
-/

open Filter MeasureTheory SchwartzMap FourierTransform TopologicalSpace Set Topology
open scoped ENNReal ComplexConjugate ComplexInnerProductSpace
noncomputable section
set_option autoImplicit false
namespace KiwiLean.R403.Transfer.Action
open Trace
local notation "adj" => ContinuousLinearMap.adjoint

variable {E X L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {a : Action E μ} {t : L →L[ℝ] E}
local notation "H" => Lp ℂ 2 μ

def TwistsBy (a : Action E μ) (t : L →L[ℝ] E) (b : H) (Z : EndSec L H) : Prop :=
  ∀ f, ∀ᵐ x, ∀ᵐ ω ∂μ, Z f x ω = (a.koopman (t x) b) ω * f x ω

namespace TwistsBy
variable {b c : Lp ℂ 2 μ} {Z Y : EndSec L (Lp ℂ 2 μ)}

scoped instance : StarAddMonoid H where
  star_add f g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (f+g), Lp.coeFn_add f g, Lp.coeFn_add (star f) (star g),
      Lp.coeFn_star f, Lp.coeFn_star g] with ω h₁ h₂ h₃ h₄ h₅
    simp only [h₁,h₃,Pi.star_apply,h₂,Pi.add_apply,star_add,h₄,h₅]

scoped instance : NormedStarGroup H where
  norm_star_le f := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_star f] with ω hw
    rw [hw, Pi.star_apply,norm_star]

set_option maxHeartbeats 2000000 in
theorem adjoint (hz : TwistsBy a t b Z) : TwistsBy a t (star b) (adj Z) := by
  intro f
  have he : adj Z f = star (Z (star f)) := by
    apply ext_inner_left ℂ
    intro g
    rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hz g, hz (star f), Lp.coeFn_star f, Lp.coeFn_star (Z (star f))]
      with x hg hf hsf hsz
    simp only [Pi.star_apply] at hsf hsz
    rw [hsz,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg, hf, Lp.coeFn_star (Z (star f) x), Lp.coeFn_star (f x)]
      with ω h₁ h₂ h₃ h₄
    simp only [RCLike.inner_apply, h₁, h₃, Pi.star_apply, h₂, hsf, h₄, star_mul, star_star]
    simp only [starRingEnd_apply, star_mul]
    ring
  rw [he]
  filter_upwards [hz (star f), Lp.coeFn_star f, Lp.coeFn_star (Z (star f))]
    with x hf hsf hsz
  simp only [Pi.star_apply] at hsf hsz
  rw [hsz]
  filter_upwards [hf, Lp.coeFn_star (Z (star f) x), Lp.coeFn_star (f x),
    a.coe_koopman (t x) b, a.coe_koopman (t x) (star b),
    (a.preserving (t x)).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star b)]
    with ω h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Function.comp_apply, Pi.star_apply] at h₆
  simp only [h₂, Pi.star_apply, h₁, hsf, h₃, h₄, h₅, h₆, star_mul, star_star, mul_comm]

set_option maxHeartbeats 1200000 in
theorem bound (hz : TwistsBy a t b Z) (hy : TwistsBy a t c Y)
    (φ : 𝓢(L,ℂ)) {u : H} {C : ℝ} (hu : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ C) :
    ‖Z (packet φ u) - Y (packet φ u)‖ ≤ C * ‖b-c‖ * ‖φ.toLp 2‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hz (packet φ u), hy (packet φ u),
    Lp.coeFn_sub (Z (packet φ u)) (Y (packet φ u)), packet_ae φ u, φ.coeFn_toLp 2]
    with x hx hy' hs hp hφ
  rw [hs, Pi.sub_apply, hφ]
  have hi : C * ‖b-c‖ * ‖φ x‖ = (‖φ x‖ * C) * ‖a.koopman (t x) (b-c)‖ := by
    rw [a.norm_koopman]
    ring
  rw [hi, map_sub]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (Z (packet φ u) x) (Y (packet φ u) x), hx, hy', hu,
    Lp.coeFn_sub (a.koopman (t x) b) (a.koopman (t x) c), Lp.coeFn_smul (φ x) u]
    with ω h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁,Pi.sub_apply,h₂,h₃,← sub_mul,h₅,Pi.sub_apply,hp,h₆,Pi.smul_apply,
    norm_mul,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ (norm_nonneg _)) (norm_nonneg _)

set_option maxHeartbeats 1200000 in
theorem converge {B : ℕ → H} {W : ℕ → EndSec L H}
    (hw : ∀ i, TwistsBy a t (B i) (W i)) (hz : TwistsBy a t b Z)
    (h : Tendsto B atTop (𝓝 b)) (φ : 𝓢(L,ℂ))
    {u : H} {C : ℝ} (hu : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ C) :
    Tendsto (fun i ↦ W i (packet φ u)) atTop (𝓝 (Z (packet φ u))) := by
  have hn : Tendsto (fun i ↦ ‖B i-b‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp h
  have hc : Tendsto (fun i ↦ C * ‖B i-b‖ * ‖φ.toLp 2‖) atTop (𝓝 0) := by
    have hh := (hn.const_mul C).mul_const ‖φ.toLp 2 (volume : Measure L)‖
    rw [mul_zero,zero_mul] at hh
    exact hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun i ↦ norm_nonneg _) (fun i ↦ (hw i).bound hz φ hu) hc

#print axioms adjoint
#print axioms converge
end TwistsBy
end KiwiLean.R403.Transfer.Action
