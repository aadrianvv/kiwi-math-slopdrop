import KiwiLean.R033.SecondWallSquare
import KiwiLean.R033.SecondDriftMesh
import KiwiLean.R033.EscapeComparison

/-! Transfer uniform softening costs and limiting ratios to the
two retained signs by taking nonnegative square roots. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

variable (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))

include ind noise

theorem symmetricSecond_zero_pos {h : ℕ} (wh : 2 ≤ h) (η : ℝ) :
    0 < (Measure.pi (fun _ : Fin 3 => W)).real (symmetricSecondEvent F h 0 η) := by
  have pos := symmetric_zero_pos F W ind noise wh η
  rw [←symmetricSecond_square F W ind noise h] at pos
  apply lt_of_le_of_ne measureReal_nonneg
  intro z
  rw [←z,zero_pow (by decide : 2 ≠ 0)] at pos
  exact lt_irrefl _ pos

theorem second_power_positive {h : ℕ} (wh : 2 ≤ h) (p : ℝ) {D : ℝ} (dn : 0 ≤ D) :
    0 < (Measure.pi (fun _ : Fin 3 => W)).real (secondPowerEvent F h p D) := by
  have pos := escape_coat_positive F W ind noise wh p dn
  have eq := second_wall_square F W ind noise h (escapeCoat h p D) (powerCoat_cont ..)
  apply lt_of_le_of_ne measureReal_nonneg
  intro z
  apply pos.ne'
  refine eq.symm.trans ?_
  change (Measure.pi (fun _ : Fin 3 => W)).real (secondPowerEvent F h p D)^2 = 0
  rw [←z,zero_pow (by decide : 2 ≠ 0)]

theorem second_power_price {p D : ℝ} (pp : 1 < p) (dn : 0 ≤ D) :
    ∃ U : ℝ, 0 < U ∧ ∀ {h : ℕ}, 2 ≤ h → ∀ η : ℝ,
      let V := Measure.pi fun _ : Fin 3 => W
      V.real (secondPowerEvent F h p D) ≤ U * V.real (symmetricSecondEvent F h 0 η) := by
  obtain ⟨U,up,pay⟩ := escape_power_price F W ind noise pp dn
  refine ⟨sqrt U,sqrt_pos.mpr up,?_⟩
  intro h wh η V
  apply (sq_le_sq₀ measureReal_nonneg (mul_nonneg (sqrt_nonneg _) measureReal_nonneg)).mp
  change V.real (secondWall F h (escapeCoat h p D)) ^ 2 ≤ _
  rw [second_wall_square F W ind noise h (escapeCoat h p D) (powerCoat_cont ..),mul_pow,sq_sqrt up.le,
    symmetricSecond_square F W ind noise h]
  exact pay wh η

theorem second_excess_price {p D η ε : ℝ} (pp : 1 < p) (dn : 0 ≤ D) (hp : 0 < η) (ep : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {h : ℕ}, 2 ≤ h →
      let V := Measure.pi fun _ : Fin 3 => W
      V.real (secondPowerEvent F h p D \ symmetricSecondEvent F h L η) ≤
        ε * V.real (symmetricSecondEvent F h 0 η) := by
  filter_upwards [escape_excess_price F W ind noise pp dn hp (pow_pos ep 2)] with L pay
  intro h wh V
  apply (sq_le_sq₀ measureReal_nonneg (mul_nonneg ep.le measureReal_nonneg)).mp
  rw [mul_pow,symmetricSecond_square F W ind noise h]
  exact (second_wall_loss F W ind noise h (escapeCoat h p D) (powerCoat_cont ..) L η).trans (pay wh)

theorem second_wall_ratio_limit {d : ℕ → ℕ} (big : Tendsto d atTop atTop)
    (d4 : ∀ n, 4 ≤ d n) {L η : ℝ} (lp : 0 ≤ L) (hp : 0 < η) :
    let V := Measure.pi fun _ : Fin 3 => W
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => V.real (symmetricSecondEvent F (terminalCut (d n)) L η) /
      V.real (symmetricSecondEvent F (terminalCut (d n)) 0 η)) atTop (𝓝 c) := by
  intro V
  obtain ⟨c,cp,lim⟩ := four_wall_ratio_limit F W ind noise big d4 lp hp
    (initial_mark_limits F W ind noise big lp η)
  refine ⟨sqrt c,sqrt_pos.mpr cp,lim.sqrt.congr ?_⟩
  intro n
  rw [←symmetricSecond_square F W ind noise _ L,←symmetricSecond_square F W ind noise _ 0,
    ←div_pow,sqrt_sq (div_nonneg measureReal_nonneg measureReal_nonneg)]

#print axioms symmetricSecond_zero_pos
#print axioms second_power_price
#print axioms second_excess_price
#print axioms second_wall_ratio_limit
end KiwiLean.R033
