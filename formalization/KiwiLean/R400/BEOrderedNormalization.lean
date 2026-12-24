import KiwiLean.R400.BECuspCharts

/-! # Exact affine normalization of the three finite boundary positions

This transports the interior chart and the three actual side intervals.
Conformal existence and ordering of its boundary preimages are separate. -/
namespace KiwiLean.R400.BEOrderedNormalization
open Complex Filter Set
open ReflectedSlit BECuspCharts
open scoped Topology
noncomputable section

def slope (b₁ b₂ : ℝ) := (b₂ - b₁) / 2
def center (b₁ b₂ : ℝ) := (b₂ + b₁) / 2
def parameter (b₀ b₁ b₂ : ℝ) := (center b₁ b₂ - b₀) / slope b₁ b₂
def affine (b₁ b₂ : ℝ) (z : ℂ) : ℂ :=
  (slope b₁ b₂ : ℂ) * z + (center b₁ b₂ : ℂ)

theorem slope_pos {b₁ b₂ : ℝ} (h : b₁ < b₂) : 0 < slope b₁ b₂ := by
  unfold slope
  positivity

theorem affine_im (b₁ b₂ : ℝ) (z : ℂ) :
    (affine b₁ b₂ z).im = slope b₁ b₂ * z.im := by
  simp [affine, Complex.mul_im]

theorem affine_real (b₁ b₂ x : ℝ) :
    affine b₁ b₂ (x : ℂ) = ((slope b₁ b₂ * x + center b₁ b₂ : ℝ) : ℂ) := by
  push_cast
  rfl

theorem parameter_gt_one {b₀ b₁ b₂ : ℝ} (h₀ : b₀ < b₁) (h₁ : b₁ < b₂) :
    1 < parameter b₀ b₁ b₂ := by
  unfold parameter
  rw [lt_div_iff₀ (slope_pos h₁), one_mul]
  unfold slope center
  linarith

theorem affine_minus_parameter {b₀ b₁ b₂ : ℝ} (h₁ : b₁ < b₂) :
    slope b₁ b₂ * (-parameter b₀ b₁ b₂) + center b₁ b₂ = b₀ := by
  unfold parameter
  rw [mul_neg, mul_comm (slope b₁ b₂), div_mul_cancel₀ _ (slope_pos h₁).ne']
  ring

theorem affine_minus_one (b₁ b₂ : ℝ) :
    slope b₁ b₂ * (-1) + center b₁ b₂ = b₁ := by unfold slope center; ring

theorem affine_one (b₁ b₂ : ℝ) :
    slope b₁ b₂ * 1 + center b₁ b₂ = b₂ := by unfold slope center; ring

theorem affine_real_strictMono {b₁ b₂ : ℝ} (h₁ : b₁ < b₂) :
    StrictMono (fun x : ℝ => slope b₁ b₂ * x + center b₁ b₂) := by
  intro x y h
  change slope b₁ b₂ * x + center b₁ b₂ < slope b₁ b₂ * y + center b₁ b₂
  linarith [mul_lt_mul_of_pos_left h (slope_pos h₁)]

/-- Analyticity and the exact side assignments required by the
normalized chart, before its real source coordinate is fixed. -/
structure OrderedChart (b₀ b₁ b₂ : ℝ) where
  chart : ℂ → ℂ
  holomorphic : AnalyticOnNhd ℂ chart upperHalf
  interior : MapsTo chart upperHalf quadrilateral
  continuous : ContinuousOn chart closedUpper
  atLeftCusp : chart (b₀ : ℂ) = 0
  left : ∀ x : ℝ, x < b₀ → chart (x : ℂ) ∈ slitSide ∧ (chart (x : ℂ)).re = 0
  round : ∀ x : ℝ, b₀ < x → x < b₁ →
    chart (x : ℂ) ∈ slitSide ∧ Complex.normSq (chart (x : ℂ) - 1/2) = 1/4
  right : ∀ x : ℝ, b₂ < x → chart (x : ℂ) ∈ slitSide ∧ (chart (x : ℂ)).re = 2

def normalize {b₀ b₁ b₂ : ℝ} (h₁ : b₁ < b₂)
    (F : OrderedChart b₀ b₁ b₂) :
    NormalizedQuadrilateral (parameter b₀ b₁ b₂) where
  chart := F.chart ∘ affine b₁ b₂
  analytic := by
    have hA : AnalyticOnNhd ℂ (affine b₁ b₂) upperHalf := by
      intro z _
      exact (analyticAt_const.mul analyticAt_id).add analyticAt_const
    refine F.holomorphic.comp hA ?_
    intro z hz
    change 0 < (affine b₁ b₂ z).im
    rw [affine_im]
    exact mul_pos (slope_pos h₁) hz
  mapsQuadrilateral := by
    intro z hz
    apply F.interior
    change 0 < (affine b₁ b₂ z).im
    rw [affine_im]
    exact mul_pos (slope_pos h₁) hz
  continuousAtSides := by
    have hA : Continuous (affine b₁ b₂) :=
      (continuous_const.mul continuous_id).add continuous_const
    refine F.continuous.comp hA.continuousOn ?_
    intro z hz
    change 0 ≤ (affine b₁ b₂ z).im
    rw [affine_im]
    exact mul_nonneg (slope_pos h₁).le hz.2
  mapsSides := by
    intro z hz hr
    let x := z.re
    let a := parameter b₀ b₁ b₂
    let realMap := fun y : ℝ => slope b₁ b₂ * y + center b₁ b₂
    have zEq : z = (x : ℂ) := by apply Complex.ext <;> simp [x, hr]
    have away : x ≠ -a := by
      intro he
      apply hz.2
      change z = -(parameter b₀ b₁ b₂ : ℂ)
      simpa only [Complex.ofReal_neg] using (zEq.trans (congrArg Complex.ofReal he))
    have hm : StrictMono realMap := affine_real_strictMono h₁
    have hm0 : realMap (-a) = b₀ := affine_minus_parameter h₁
    have hm₁ : realMap (-1) = b₁ := affine_minus_one b₁ b₂
    have hm₂ : realMap 1 = b₂ := affine_one b₁ b₂
    rcases hz.1 with noim | below | above
    · exact (noim hr).elim
    · rcases lt_or_gt_of_ne away with nearLeft | nearRound
      · have h := F.left (realMap x) (by simpa only [hm0] using hm nearLeft)
        simpa only [Function.comp_apply, zEq, affine_real] using h.1
      · have h := F.round (realMap x)
          (by simpa only [hm0] using hm nearRound)
          (by simpa only [hm₁] using hm (show x < -1 from below))
        simpa only [Function.comp_apply, zEq, affine_real] using h.1
    · have h := F.right (realMap x) (by simpa only [hm₂] using hm (show 1 < x from above))
      simpa only [Function.comp_apply, zEq, affine_real] using h.1

end
end KiwiLean.R400.BEOrderedNormalization
