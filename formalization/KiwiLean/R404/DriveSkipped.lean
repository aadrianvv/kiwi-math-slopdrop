import KiwiLean.R404.DriveHit

/-! Discounted clock loss after a near hit. The estimate
does not require a separate control of the time spent on returns
from the boundary layer. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Transform.Radial
local notation "crit" => siteLaw critical

variable {U : Set Site} {ε K A M b : ℝ} (P : Plan U ε K A M b)

theorem signal_deficit {δ : ℝ} (z : State) (small : δ ≤ 1) (near : 2*π-z.angle ≤ δ) :
    exp (-z.clock) - (signal 1 z).re ≤ 3 * edgeConstant * δ^(1/3:ℝ) := by
  have left : π ≤ z.angle := by linarith [Real.two_le_pi]
  have e := near_right (s := 1) (by simp) ⟨left,z.range.2⟩
  rw [norm_one,mul_one] at e
  have dist : (2*π-z.angle)^(1/3:ℝ) ≤ δ^(1/3:ℝ) :=
    Real.rpow_le_rpow (sub_nonneg.mpr z.range.2) near (by norm_num)
  have f : (decay 1 z.clock).re = exp (-z.clock) := by simp [decay,Complex.exp_re]
  rw [← f,← Complex.sub_re]
  apply (Complex.re_le_norm _).trans
  rw [signal,← mul_one (decay 1 z.clock),mul_assoc,one_mul,← mul_sub,norm_mul]
  have ec := edgeConstant_pos
  exact (mul_le_of_le_one_left (norm_nonneg _) (decay_le rfl z.elapsed)).trans
    (e.trans (mul_le_mul_of_nonneg_left dist (by positivity)))

def signalRemainder (δ : ℝ) (ω : Config) :=
  signal 1 (P.trace.terminal ω) - signal 1 (P.trace.atTime (layerHit P δ ω) ω)

theorem discrepancy {δ : ℝ} (dp : 0 ≤ δ) (small : δ ≤ 1) (ω : Config) :
    skipped P δ ω + (signalRemainder P δ ω).re ≤ 3 * edgeConstant * δ^(1/3:ℝ) := by
  unfold skipped signalRemainder Trace.terminal
  change _ + (signal 1 (P.trace.atTime U.ncard ω) - _).re ≤ _
  rw [P.time le_rfl,P.time (hit_bound P δ ω),Complex.sub_re]
  rcases hit_spec P δ ω with eq|near
  · rw [eq,sub_self,sub_self,zero_add]
    have ec := edgeConstant_pos
    positivity
  have a := signal_deficit (P.view (P.stage (layerHit P δ ω) ω)).state small near
  have e := (Complex.re_le_norm _).trans
    (signal_norm (s:=1) rfl (P.view (P.stage U.ncard ω)).state)
  unfold time
  linarith only [a,e]

theorem mean_skipped (fin : U.Finite) {δ : ℝ} (dp : 0 ≤ δ) (ds : δ ≤ 1)
    {C : ℝ} (h : Controlled P.trace ε b C) (rp : 1 ≤ radius U)
    (ep : 0 < ε) (small : ε ≤ 1) (cp : 0 < C) :
    (∫ ω, skipped P δ ω ∂crit) ≤ 3 * edgeConstant * δ^(1/3:ℝ) +
      size 1 ^ 4 * (2*C^2*budget U*ε^6) := by
  have r : Reads U (signalRemainder P δ) := by
    intro ω ν he
    unfold signalRemainder
    rw [hit_reads P δ ω ν he,P.trace.terminal_local ω ν he,P.trace.atTime_local _ ω ν he]
  have ri := r.integrable fin
  have m := integral_mono (((skipped_local P δ).integrable fin).add ri.re)
    (integrable_const _) (fun ω => discrepancy P dp ds ω)
  simp only [Pi.add_apply] at m
  rw [integral_add ((skipped_local P δ).integrable fin) ri.re,integral_re ri,integral_const,
    probReal_univ,one_smul] at m
  have n := (neg_le_abs _).trans ((Complex.abs_re_le_norm (∫ ω, signalRemainder P δ ω ∂crit)).trans
    (optional_signal P fin (hit_stop P δ) h rp ep small cp))
  change (∫ ω, skipped P δ ω ∂crit) + (∫ ω, signalRemainder P δ ω ∂crit).re ≤ _ at m
  linarith only [m,n]

#print axioms mean_skipped

end
end KiwiLean.R404.Triangular.Drive
