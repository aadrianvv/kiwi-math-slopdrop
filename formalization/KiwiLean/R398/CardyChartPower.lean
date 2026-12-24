import KiwiLean.R398.CardyChartLayers

/-!
# Uniform chart-arm modulus down to the physical cutoff

The one-ring statement is deliberately used as a black box here:
even a worse positive input exponent can be absorbed by raising the
inner scale to a suitably small fixed power.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section


theorem chart_scale {m β h δ : ℝ} (one : 1 ≤ m) (dp : 0 ≤ δ)
    (low : m^(-Crosscut.exponent) ≤ h) (le : Crosscut.exponent * δ ≤ β) :
    m^(-β) ≤ h^δ := by
  have mp := (zero_le_one.trans one)
  calc
    _ ≤ m^(-(Crosscut.exponent*δ)) := rpow_le_rpow_of_exponent_le one (neg_le_neg le)
    _ = (m^(-Crosscut.exponent))^δ := by rw [← rpow_mul mp,neg_mul]
    _ ≤ _ := rpow_le_rpow (by positivity) low dp

theorem critical_chartArm_power :
    ∃ ξ K M : ℝ, 0 < ξ ∧ 0 < K ∧
      ∀ (V : Set Site), Domain V → ∀ D : Pointed V, M ≤ radius V →
        ∀ h : ℝ, radius V^(-Crosscut.exponent) ≤ h → h ≤ 1/100 → ∀ t : ℝ,
          (siteLaw critical).real (chartArm D t h) ≤ K*h^ξ := by
  obtain ⟨A,β,L,p,ap,bp,pp,ps,gap⟩ := ringGap
  let δ := min 1 (min holder β / Crosscut.exponent)
  let B := max 8 (max A (4*tileConstant))
  let r := layerExponent 32 p
  have rp : 0 < r := layerExponent_pos (by norm_num) pp ps
  have cp : 0 < Crosscut.exponent := by norm_num [Crosscut.exponent]
  have dp : 0 < δ := lt_min zero_lt_one (div_pos (lt_min holder_pos bp) cp)
  have cut : Crosscut.exponent*δ ≤ min holder β :=
    (le_div_iff₀' cp).mp (min_le_right _ _)
  have bl : 8 ≤ B := le_max_left _ _
  have blo : 0 < B := lt_of_lt_of_le (by norm_num) bl
  refine ⟨δ*r,2*(32^r*(B/(1/100))^r),max 1 L,mul_pos dp rp,by positivity,?_⟩
  intro V dom D hi h low sm t
  obtain ⟨one,large⟩ := max_le_iff.mp hi
  have mp := zero_lt_one.trans_le one
  have hp := (rpow_pos_of_pos mp _).trans_le low
  have start : 8*h ≤ B*h^δ := by
    have le := rpow_le_rpow_of_exponent_ge hp (by linarith only [sm])
      (show δ ≤ 1 from min_le_left _ _)
    rw [rpow_one] at le
    exact mul_le_mul bl le hp.le blo.le
  have mesh : 4*localError tileConstant holder V ≤ B*h^δ := by
    rw [localError,← mul_assoc]
    exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
      (chart_scale one dp.le low (cut.trans (min_le_left _ _))) (by positivity) blo.le
  have lower : localError A β V ≤ B*h^δ :=
    mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      (chart_scale one dp.le low (cut.trans (min_le_right _ _))) (by positivity) blo.le
  have blocked : Blocked V (D.repoint t).coord (B*h^δ) (1/100) p :=
    fun s hs => gap V dom (D.repoint t) large s (lower.trans hs)
  apply (chartArm_layers dom D t pp ps (by positivity) mesh start blocked).trans_eq
  change 2*(32^r*(B*h^δ/(1/100))^r) = _
  rw [show B*h^δ/(1/100) = B/(1/100)*h^δ by ring,
    mul_rpow (by positivity) (by positivity),← rpow_mul hp.le]
  ring

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
