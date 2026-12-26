import KiwiLean.R404.DriveOne
import KiwiLean.R404.DriveReserve

/-! A one-step continuation estimate for a complex
characteristic function. The random stopping time and its
correlation with the tip contribute to the same clock cost. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "μ" => siteLaw critical
variable {ι : Type} {X : ι → Frame} {i : ι} {ε K A C L T a : ℝ} (r : Round X i ε K A)

theorem weighted (h : Control L A C ε) (ap : |a| ≤ L) (before : (X i).state.clock < T)
    (z : ι → ℂ) (ih : ∀ j, ‖z j - 1‖ ≤ charge L C * mesh ε * reserve L T (X j).state.clock) (ω) :
    ‖turn r a ω * z (r.dest ω) - turn r a ω‖ ≤
      charge L C * mesh ε * (reserve L T (X i).state.clock - step r ω) := by
  have p := mul_nonneg (charge_nn h.lp h.cp) h.pos.le
  have kin := (r.kinetic ω).jump
  have tick : step r ω ≤ 2 := kin.tick.trans (by nlinarith [h.pos,h.small])
  rw [← mul_sub_one,norm_mul]
  apply (mul_le_mul_of_nonneg_left (ih (r.dest ω)) (norm_nonneg _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (consume ap before kin.elapsed tick _) p

theorem backward (h : Control L A C ε) (ap : |a| ≤ L) (before : (X i).state.clock < T)
    (z : ι → ℂ) (ih : ∀ j, ‖z j - 1‖ ≤ charge L C * mesh ε * reserve L T (X j).state.clock) :
    ‖(∫ ω, turn r a ω * z (r.dest ω) ∂μ) - 1‖ ≤
      charge L C * mesh ε * reserve L T (X i).state.clock := by
  let W := reserve L T (X i).state.clock
  let c := charge L C * mesh ε
  have t : Integrable (turn r a) μ := (read_step r (factor a)).integrable (fe r)
  have f : Integrable (fun ω => turn r a ω * z (r.dest ω)) μ := by
    refine Reads.integrable ?_ (fe r)
    intro ω ν he
    simp only [turn,step,Round.dest,Round.tip,Function.comp_apply,read_round r ω ν he]
  have s : Integrable (step r) μ := (read_step r (fun _ y => y)).integrable (fe r)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∫ ω, turn r a ω ∂μ) _).trans
  rw [← integral_sub f t]
  have bound := (norm_integral_le_integral_norm _).trans
    (integral_mono (f.sub t).norm (((integrable_const W).sub s).const_mul c)
      (weighted r h ap before z ih))
  simp only [Pi.sub_apply] at bound
  rw [integral_const_mul,integral_sub (integrable_const _) s,integral_const,probReal_univ,one_smul] at bound
  exact (add_le_add bound (single r h ap)).trans_eq (by unfold c W;ring)

#print axioms backward

end
end KiwiLean.R404.Triangular.Drive
