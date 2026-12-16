import KiwiLean.R403SubgroupSpectrum

/-! # The single-line packet frame on the same transverse sections

The tangent inclusion need not be a hyperplane. Restrict its translations
to construct the countable seeds. Restrict the normal translations to get
a second, constant, projection for any character of that line.
-/

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Real ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Transfer.Action.PacketData

open Trace

variable {E L X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [MeasurableSpace L] [BorelSpace L]
    [FiniteDimensional ℝ L] [MeasurableSpace X] {μ : Measure X}
    {a : Action E μ} {n : ℝ →L[ℝ] E} {t : L →L[ℝ] E}
    {P : Set E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}

local notation "H" => Lp ℂ 2 μ
local notation "F" => normalSpace a (n : ℝ → E) 0

omit [MeasurableSpace E] [MeasurableSpace L] [BorelSpace L] [BorelSpace E] in
theorem adjoint_tangent (hi : ∀ x y, inner ℝ (t x) (t y) = inner ℝ x y) (x : L) :
    t.adjoint (t x) = x := by
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,hi]

set_option maxHeartbeats 2400000 in
theorem line_seeds [IsProbabilityMeasure μ] [SeparableSpace H]
    {v : F} (D : PacketData a F v ((2 * π) • t)) (hv : ∀ᵐ ω ∂μ, (v : H) ω = 1)
    (hi : ∀ x y, inner ℝ (t x) (t y) = inner ℝ x y)
    (hp : ∀ B, MeasurableSet B → IsStarProjection (P B)) (ht : HasMoments P a.koopman) :
    Nonempty (D.toTracePackets.system.Seeds) := by
  have invv (y : L) : a.koopman (t y) (v : H) = v := by
    apply Lp.ext
    filter_upwards [a.coe_koopman (t y) (v : H),hv,
      (a.preserving (t y)).quasiMeasurePreserving.ae_eq_comp hv] with ω ho h₁ h₂
    change (v : H) (a.τ (t y) ω) = 1 at h₂
    rw [ho,h₁,h₂]
  have vn : ‖(v : H)‖ = 1 := by
    have e : (v : H) = Lp.const 2 μ (1 : ℂ) := by
      apply Lp.ext
      filter_upwards [hv,Lp.coeFn_const 2 μ (1 : ℂ)] with ω h₁ h₂
      exact h₁.trans h₂.symm
    rw [e]
    simp [Lp.norm_const _ _ _ (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
  have hp' (B : Set L) (hb : MeasurableSet B) : IsStarProjection (P (t.adjoint ⁻¹' B)) :=
    hp _ (t.adjoint.continuous.measurable hb)
  have atom := atom_of_invariant (ht.pullback t) (hp' _ (measurableSet_singleton 0)) v vn invv
  obtain ⟨Y,hY,hc⟩ := D.subgroup_lifts t (ContinuousLinearMap.id ℝ L) hi
    (fun y => ⟨0,by rw [adjoint_tangent hi,sub_self,map_zero]⟩)
  obtain ⟨bands⟩ := D.toTracePackets.spectral_bands hp' (ht.pullback t) hY hc
    (fun _ => rfl) (j := (F).subtypeL) atom
  obtain ⟨multipliers⟩ := D.normal_multipliers hv
  obtain ⟨J,hJ⟩ := Acts.const L (F).subtypeL
  have jn : ‖J‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hJ f] with s h
    rw [h,one_mul]
    rfl
  exact ⟨D.toTracePackets.seeds bands multipliers hJ jn (D.inclusion_intertwines hJ)⟩

set_option maxHeartbeats 2400000 in
theorem tangential_cut [SeparableSpace H] {v : F} (D : PacketData a F v ((2 * π) • t))
    (hi : ∀ x y, inner ℝ (t x) (t y) = inner ℝ x y)
    (hp : ∀ B, MeasurableSet B → IsStarProjection (P B)) (ht : HasMoments P a.koopman)
    {B : Set L} (hb : MeasurableSet B) :
    ∃ Z : EndSec L H, Acts Z (fun x => P {θ | x + t.adjoint θ ∈ B}) ∧
      IsStarProjection Z ∧ Z ∈ D.toTracePackets.alg := by
  obtain ⟨Y,hY,hc⟩ := D.subgroup_lifts t (ContinuousLinearMap.id ℝ L) hi
    (fun y => ⟨0,by rw [adjoint_tangent hi,sub_self,map_zero]⟩)
  exact PacketSystem.shifted_exists (fun _ h => hp _ (t.adjoint.continuous.measurable h))
    (ht.pullback t) hY hc hb

set_option maxHeartbeats 2400000 in
theorem normal_cut [SeparableSpace H] {v : F} (D : PacketData a F v ((2 * π) • t))
    (hz : ∀ s x, inner ℝ (n s) (t x) = 0)
    (hp : ∀ B, MeasurableSet B → IsStarProjection (P B)) (ht : HasMoments P a.koopman)
    (g : ℝ) :
    ∃ Z : EndSec L H, Acts Z (fun _ => P {θ | n.adjoint θ = g}) ∧
      IsStarProjection Z ∧ Z ∈ D.toTracePackets.alg := by
  have he (y : ℝ) : t.adjoint (n y) = 0 := by
    apply ext_inner_right ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_left,hz,inner_zero_left]
  obtain ⟨Y,hY,hc⟩ := D.subgroup_lifts n (0 : L →L[ℝ] ℝ)
    (fun s y => by rw [real_inner_comm,hz,zero_apply,inner_zero_left])
    (fun y => ⟨y,by rw [he,map_zero,sub_zero]⟩)
  obtain ⟨Z,hZ,hpZ,hmZ⟩ := PacketSystem.shifted_exists
    (fun _ h => hp _ (n.adjoint.continuous.measurable h)) (ht.pullback n) hY hc
    (measurableSet_singleton g)
  refine ⟨Z,?_,hpZ,hmZ⟩
  have heq : (fun x : L =>
      P (n.adjoint ⁻¹' frequencyShift (0 : L →L[ℝ] ℝ) {g} x)) =
      (fun _ => P {θ | n.adjoint θ = g}) := by
    funext x
    congr 1
    ext θ
    simp [frequencyShift]
  rwa [heq] at hZ

end KiwiLean.R403.Transfer.Action.PacketData
