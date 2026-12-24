import KiwiLean.R403ActualTransport
import KiwiLean.R403Multiplier

/-!
# R403 Part II §3: propagation by the stationary comparison

The bound depends on the L¹ norm of the original multiplier field B,
not on the row, number of columns or point p of translation.
-/
open MeasureTheory Filter TopologicalSpace Set
open scoped ENNReal ComplexInnerProductSpace Real
noncomputable section
set_option autoImplicit false
namespace KiwiLean.R403
open Trace Cotlar
namespace StationaryFormula
variable {E H L F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M B T : E → H →L[ℂ] H} {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {Y Z : E → EndSec L H} {N : EndSec L H}

lemma lift_bound {Q : EndSec L H} {A : H →L[ℂ] H} (hq : Acts Q (fun _ ↦ A)) : ‖Q‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hq f] with s h
  rw [h]
  exact A.le_opNorm _

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma lift_continuous (hc : Continuous B) (hz : ∀ y, Acts (Z y) (fun _ ↦ B y)) : Continuous Z := by
  refine (Metric.continuous_iff (f := Z)).mpr fun y ε hε ↦ ?_
  obtain ⟨δ,hδ,hd⟩ := (Metric.continuous_iff (f := B)).mp hc y ε hε
  refine ⟨δ,hδ,fun z he ↦ lt_of_le_of_lt ?_ (hd z he)⟩
  refine (dist_eq_norm (Z z) (Z y)).le.trans (le_trans ?_ (dist_eq_norm (B z) (B y)).ge)
  apply lift_bound
  intro f
  rw [sub_apply]
  filter_upwards [hz z f,hz y f,Lp.coeFn_sub (Z z f) (Z y f)] with s h₁ h₂ h₃
  rw [h₃,Pi.sub_apply,h₁,h₂,sub_apply]

variable [CompleteSpace H] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {W : PacketSystem L F H} {V : E → EndSec L F} {l : L →L[ℝ] E} {p : E}

theorem propagate (h : StationaryFormula ρ M B T) (s : W.system.Seeds)
    (tr : Transport W.system Y V)
    (hy : ∀ y, Acts (Y y) (twistedTranslation l T y))
    (hz : ∀ y, Acts (Z y) (fun _ ↦ B y)) (hm : ∀ y, Z y ∈ W.alg)
    (hn : Acts N (fun x ↦ M (p + l x))) :
    W.system.Propagates N (∫ y, ‖B y‖ ∂ρ) := by
  have hb : Integrable (fun y ↦ ‖B y‖) ρ :=
    (h.multiplier.integrable_of_hasCompactSupport h.compact).norm
  have hc := lift_continuous h.multiplier hz
  have hk : Continuous (wave p) := by unfold wave; fun_prop
  refine tr.integral_stable s (W.integrates_at ρ) hb hm (fun y ↦ lift_bound (hz y))
    hk (norm_wave p) hc ?_
  intro g
  have hi : Integrable (fun y ↦ wave p y • Z y (Y y g)) ρ := by
    refine (hb.mul_const ‖g‖).mono' (hk.smul (hc.clm_apply (tr.outer.cont g))).aestronglyMeasurable ?_
    exact Eventually.of_forall fun y ↦ by
      rw [norm_smul,norm_wave,one_mul]
      simpa only [tr.outer.norm] using (Z y).le_of_opNorm_le (lift_bound (hz y)) (Y y g)
  apply ext_inner_left ℂ
  intro f
  rw [h.plane_pairing p l hn hy hz]
  refine Eq.trans ?_ (integral_inner hi f)
  simp only [inner_smul_right]

#print axioms propagate
end StationaryFormula

namespace Transfer.Action.PacketData

variable {E X L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {a : Action E μ} {l : L →L[ℝ] E}
    {F : Submodule ℂ (Lp ℂ 2 μ)} [CompleteSpace F] {v : F}
local notation "H" => Lp ℂ 2 μ
variable [SeparableSpace (Lp ℂ 2 μ)]

set_option maxHeartbeats 2200000 in
theorem multiplier_stable (D : PacketData a F v ((2 * π) • l))
    (hv : ∀ᵐ ω ∂μ, (v : H) ω = 1)
    {I : Type*} {normal : I → E}
    (levels : ∀ g : H, g ∈ F ↔ ∀ i, ∀ᵐ ω ∂μ, g (a.τ (normal i) ω) = g ω)
    (hi : ∀ x y, inner ℝ (l x) (l y) = inner ℝ x y)
    (s : D.toTracePackets.system.Seeds)
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {M B : E → H →L[ℂ] H}
    (formula : StationaryFormula ρ M B a.koopman)
    (hb : ∀ y, ∃ u : X → ℂ, Measurable u ∧ (∃ C : ℝ, ∀ᵐ ω ∂μ, ‖u ω‖ ≤ C) ∧
      ∀ f, ∀ᵐ ω ∂μ, B y f ω = u ω * f ω)
    {p : E} {N : EndSec L H} (hn : Acts N (fun x ↦ M (p + l x))) :
    N ∈ D.toTracePackets.system.stable s D.toTracePackets.additive := by
  obtain ⟨R⟩ := fibre_motion L levels formula.action
  obtain ⟨Y,hm,hy⟩ := a.twisted_family l formula.action
  have tr := R.transport D hv hi hm hy
  choose Z hz using fun y ↦ Acts.const L (B y)
  refine ⟨_,formula.propagate s tr hy hz ?_ hn⟩
  intro y
  obtain ⟨u,hu,hbound,he⟩ := hb y
  exact D.coefficient_in_trace_alg (hz y) u hu hbound he

#print axioms multiplier_stable
end Transfer.Action.PacketData
end KiwiLean.R403
