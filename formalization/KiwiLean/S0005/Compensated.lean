import KiwiLean.S0005.HeatPair
import KiwiLean.S0005.Variation

/-! # The compensated expectation identity for each mode

Integrate the Gaussian transition law in the future time variable. The
heat equation gives precisely the increment of the radial successor.
-/
noncomputable section
namespace KiwiLean.S0005
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ → Ω → ℂ}

private theorem sub_pair {X Y R : Ω → ℂ} (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (hr : MemLp R 2 μ) :
    (∫ ω, (X ω - Y ω) * R ω ∂μ) =
      (∫ ω, X ω * R ω ∂μ) - ∫ ω, Y ω * R ω ∂μ := by
  simp_rw [sub_mul]
  exact integral_sub (hx.integrable_mul hr) (hy.integrable_mul hr)

private theorem heat_step (i : Mode) (z : ℂ) {s : ℝ} (hs : s < 1) :
    heatAt i.up s 1 z - i.up.H z =
      (i.lap:ℂ) * ∫ t in Icc s 1, heatAt i s t z := by
  unfold heatAt
  rw [heat_mode i z (sub_pos.mpr hs),integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (sub_nonneg.mpr hs.le),
    ← intervalIntegral.integral_of_le hs.le]
  have he := intervalIntegral.integral_comp_sub_right (a:=s) (b:=1)
    (fun u => ∫ w, i.H (z+w) ∂planeNormal u) s
  rw [sub_self] at he
  rw [he]

variable [IsProbabilityMeasure μ]

private theorem u_pair (h : Brownian μ W) (i a : Mode) (I : List Mode)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ ω, ((Observations.atTime W 1).U i ω - (Observations.atTime W s).U i ω) *
      (Observations.atTime W s).raw a I ω ∂μ) =
    ∫ ω, (∫ t in Icc s 1, heatAt i s t (W s ω)) *
      (Observations.atTime W s).raw a I ω ∂μ := by
  rw [← h.heat_pair i a I hs]
  apply integral_congr_ae
  filter_upwards [((h.at_joint_mem i le_rfl).integrable (by norm_num)).prod_left_ae]
    with ω hω
  have he := split_time (g:=fun t => i.H (W t ω)) hω hs
  change ((∫ t in Icc (0:ℝ) 1, i.H (W t ω)) - (∫ t in Icc (0:ℝ) s, i.H (W t ω))) * _ = _
  rw [← he,add_sub_cancel_left]

private theorem u_mem (h : Brownian μ W) (i : Mode) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    MemLp ((Observations.atTime W s).U i) 2 μ := by
  simpa using (h.occupationBounds i).mem (occupation_meas h.measurable i)
    (m:=2) (by decide) hs

private theorem b_pair (h : Brownian μ W) (i : Mode) {R : Ω → ℂ} (hr : MemLp R 2 μ)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ ω, (Observations.atTime W s).B i ω * R ω ∂μ) =
      (∫ ω, i.up.H (W s ω) * R ω ∂μ) -
        (i.lap:ℂ) * ∫ ω, (Observations.atTime W s).U i ω * R ω ∂μ := by
  have he := sub_pair (h.at_mem i.up hs) ((u_mem h i hs).const_mul (i.lap:ℂ)) hr
  simp_rw [mul_assoc,integral_const_mul] at he
  exact he

theorem Brownian.compensated (h : Brownian μ W) : Compensated μ W := by
  intro i a I s hs
  rcases hs.2.eq_or_lt with rfl | hs'
  · rfl
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hr := h.raw_mem a I hs
  have he := sub_pair (h.heat_mem i.up hs) (h.at_mem i.up hs) hr
  simp_rw [heat_step i _ hs',mul_assoc,integral_const_mul] at he
  rw [← u_pair h i a I hs,sub_pair (u_mem h i h1) (u_mem h i hs) hr] at he
  change (∫ ω, (Observations.atTime W 1).B i ω * (Observations.atTime W s).raw a I ω ∂μ) = _
  rw [b_pair h i hr h1,b_pair h i hr hs,h.transition i.up a I hs.1 hs' le_rfl]
  unfold heatAt at he
  linear_combination -he

#print axioms Brownian.compensated
end KiwiLean.S0005
