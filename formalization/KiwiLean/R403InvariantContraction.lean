import KiwiLean.R403CharacterCompression

/-! The projection to Koopman invariants is an essential-supremum
contraction. Orthogonality is tested against the projected vector on
the invariant set where its norm would exceed the original bound. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace Topology
noncomputable section

namespace KiwiLean.R403.Transfer.Action

variable {E X I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    (a : Action E μ) (t : I → E)

local notation "H" => Lp ℂ 2 μ

def cutTailFn (f : H) (C : ℝ) (ω : X) : ℂ := if C < ‖f ω‖ then f ω else 0

theorem cutTailFn_memLp (f : H) (C : ℝ) : MemLp (cutTailFn f C) 2 μ := by
  have hm : Measurable (cutTailFn f C) := by
    exact Measurable.ite (measurableSet_lt measurable_const (Lp.stronglyMeasurable f).measurable.norm)
      (Lp.stronglyMeasurable f).measurable measurable_const
  apply (Lp.memLp f).norm.mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun ω ↦ by
    by_cases h : C < ‖f ω‖ <;> simp [cutTailFn,h]

def cutTail (f : H) (C : ℝ) : H := (cutTailFn_memLp f C).toLp (cutTailFn f C)

theorem cutTail_mem_character {f : H} {z : E} (hf : f ∈ normalSpace a t z) (C : ℝ) :
    cutTail f C ∈ normalSpace a t z := by
  apply (normalSpace_iff a t z _).mpr
  intro i
  have eq : ∀ᵐ ω ∂μ, cutTail f C ω = cutTailFn f C ω := (cutTailFn_memLp f C).coeFn_toLp
  filter_upwards [eq, (a.preserving (t i)).quasiMeasurePreserving.ae_eq_comp eq,
    (normalSpace_iff a t z f).mp hf i] with ω h₁ h₂ h₃
  change cutTail f C (a.τ (t i) ω) = cutTailFn f C (a.τ (t i) ω) at h₂
  rw [h₁,h₂]
  simp [cutTailFn,h₃,normalWeight_norm,mul_ite]

theorem invariants_projection_bound (b : H) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ ω ∂μ, ‖b ω‖ ≤ C) :
    ∀ᵐ ω ∂μ, ‖((normalSpace a t 0).starProjection b : H) ω‖ ≤ C := by
  let V := normalSpace a t 0
  let u := V.starProjection b
  let v := cutTail u C
  have hv : v ∈ V := cutTail_mem_character a t (Submodule.starProjection_apply_mem V b) C
  have orth := V.starProjection_inner_eq_zero b v hv
  have orth' : ⟪u - b,v⟫ = (0 : ℂ) := by
    rw [← neg_sub,inner_neg_left,orth,neg_zero]
  have hi := L2.integrable_inner (𝕜 := ℂ) (u-b) v
  have zero : ∫ ω, RCLike.re (⟪(u-b) ω,v ω⟫ : ℂ) ∂μ = 0 := by
    rw [integral_re hi, ← L2.inner_def, orth', map_zero]
  have eqv : ∀ᵐ ω ∂μ, v ω = cutTailFn u C ω := (cutTailFn_memLp u C).coeFn_toLp
  have point : ∀ᵐ ω ∂μ,
      0 ≤ RCLike.re (⟪(u-b) ω,v ω⟫ : ℂ) ∧
        (C < ‖u ω‖ → 0 < RCLike.re (⟪(u-b) ω,v ω⟫ : ℂ)) := by
    filter_upwards [hb, eqv, Lp.coeFn_sub u b] with ω hb hv hs
    rw [hv, hs]
    change 0 ≤ RCLike.re (⟪u ω-b ω,cutTailFn u C ω⟫ : ℂ) ∧
        (C < ‖u ω‖ → 0 < RCLike.re (⟪u ω-b ω,cutTailFn u C ω⟫ : ℂ))
    by_cases h : C < ‖u ω‖
    · simp only [cutTailFn, ite_eq_left h, inner_sub_left, map_sub, inner_self_eq_norm_sq_to_K]
      rw [← RCLike.ofReal_pow, RCLike.ofReal_re, pow_two]
      have hI : RCLike.re (⟪b ω,u ω⟫ : ℂ) < ‖u ω‖ * ‖u ω‖ :=
        (re_inner_le_norm (b ω) (u ω)).trans_lt
          (mul_lt_mul_of_pos_right (hb.trans_lt h) (hC.trans_lt h))
      exact ⟨by linarith, fun _ ↦ by linarith⟩
    · simp [cutTailFn,h]
  have az := (integral_eq_zero_iff_of_nonneg_ae (point.mono fun _ h ↦ h.1) hi.re).mp zero
  filter_upwards [point,az] with ω hw h0
  exact le_of_not_gt fun h ↦ (hw.2 h).ne' h0

#print axioms invariants_projection_bound

end KiwiLean.R403.Transfer.Action
