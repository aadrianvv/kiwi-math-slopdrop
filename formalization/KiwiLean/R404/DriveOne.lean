import KiwiLean.R404.DriveDrift

/-! The one-step martingale error is bounded by the
mesh times the expected amount of clock consumed. This avoids
any assumption on the number of adaptive reveals. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "ν₀" => siteLaw critical
variable {ι : Type} {X : ι → Frame} {i : ι} {ε K A C L a : ℝ} (r : Round X i ε K A)

def charge (L C : ℝ) := 8*(cost L+(L+L^2/2)*C)
def turn (a : ℝ) (ω : Config) := factor a (r.tip ω) (step r ω)

theorem charge_nn (lp : 0 ≤ L) (cp : 0 ≤ C) : 0 ≤ charge L C := by
  unfold charge cost cap
  positivity

theorem single (h : Control L A C ε) (ap : |a| ≤ L) :
    ‖(∫ ω, turn r a ω ∂ν₀) - 1‖ ≤ charge L C * mesh ε * ∫ ω, step r ω ∂ν₀ := by
  let g := fun ω => drift a (r.tip ω) (step r ω)
  let f := fun ω => turn r a ω - (1+g ω)
  have bd (ω) : ‖f ω‖ ≤ cost L * mesh ε^3 := by
    have k := r.kinetic ω
    exact small_error h.lp ap h.pos h.small h.tiny k.tip k.jump.elapsed k.jump.tick
  have b := norm_integral_le_of_norm_le_const (μ:=ν₀) (Eventually.of_forall bd)
  rw [probReal_univ,mul_one] at b
  have q : Integrable g ν₀ := (read_step r (drift a)).integrable (fe r)
  have t : Integrable (turn r a) ν₀ := (read_step r (factor a)).integrable (fe r)
  unfold f at b
  have iq : Integrable (fun ω => 1+g ω) ν₀ := (integrable_const _).add q
  rw [integral_sub t iq,integral_add (integrable_const _) q,
    integral_const,probReal_univ,one_smul] at b
  have err : ‖(∫ ω, turn r a ω ∂ν₀) - 1‖ ≤
      cost L * mesh ε^3 + (L+L^2/2)*(C * mesh ε ^ 3) := by
    have e := (norm_add_le ..).trans (add_le_add b (drift_bound r h ap))
    change ‖(∫ ω, turn r a ω ∂ν₀) - (1+∫ ω, g ω ∂ν₀)+(∫ ω, g ω ∂ν₀)‖ ≤ _ at e
    simpa only [← sub_sub,sub_add_cancel] using e
  have step_low := (h.every r).2.2
  exact err.trans ((show _ = charge L C * mesh ε * (1/8*mesh ε^2) by unfold charge;ring).trans_le
    (mul_le_mul_of_nonneg_left step_low (mul_nonneg (charge_nn h.lp h.cp) h.pos.le)))

#print axioms single

end
end KiwiLean.R404.Triangular.Drive
