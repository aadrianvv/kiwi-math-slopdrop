import KiwiLean.R398.StopDrift

/-!
# The clock bounds the expected number of active blocks

The lower bound on mean clock consumption is required only on active
cells. The cumulative bound follows by telescoping the clock itself.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Set Filter MeasureTheory Radial
open scoped Real Topology
noncomputable section

theorem Trace.sum_bound {U : Set Site} (T : Trace U) (fin : U.Finite)
    {g : State → ℝ} {a : ℝ} (zero : g initial = 0) (bound : ∀ ω, g (T.terminal ω) ≤ a) :
    (∑ i : T.Index, (T.block i).delta g) ≤ a := by
  rw [T.telescope fin g,zero,sub_zero]
  have est := integral_mono (T.integrable fin g T.height)
    (integrable_const a) (show (fun ω => g (T.atTime T.height ω)) ≤ fun _ => a from bound)
  rw [integral_const,probReal_univ,one_smul] at est
  exact est

theorem Block.clock_mean (B : Block) : B.delta State.clock = B.mean (dt B.start) := rfl
theorem Block.angle_mean (B : Block) : B.delta State.angle = B.mean (dx B.start) := rfl

theorem Trace.count {U : Set Site} (T : Trace U) (fin : U.Finite) {ε c : ℝ}
    (cp : 0 < c) (bound : ∀ ω, (T.terminal ω).clock ≤ budget U)
    (tick : ∀ i : T.Index, (T.block i).Active →
      c * mesh ε ^ 2 * (T.block i).mass ≤ (T.block i).mean (dt (T.block i).start)) :
    (∑ i : T.Index, (T.block i).work ε) ≤ (1/c) * budget U := by
  have step (i : T.Index) : c * (T.block i).work ε ≤ (T.block i).delta State.clock := by
    by_cases active : (T.block i).Active
    · rw [Block.work,ite_eq_left active,Block.clock_mean]
      linarith only [tick i active]
    · rw [Block.work,ite_eq_right active,mul_zero,
        Block.delta_inactive (T.cell_measurable fin i) active]
  have sum := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)).trans
    (T.sum_bound fin (g := State.clock) rfl bound)
  rw [← Finset.mul_sum] at sum
  rw [one_div,inv_mul_eq_div,le_div_iff₀ cp,mul_comm]
  exact sum

theorem Trace.complex_drift {U : Set Site} (T : Trace U) (fin : U.Finite) {ε K D : ℝ}
    (ep : 0 < ε) (small : ε ≤ 1) (kp : 1 ≤ K) (tiny : 2*K*mesh ε ≤ ε)
    (mom : ∀ i : T.Index, (T.block i).Active → Moments (T.block i) ε K D)
    (i : T.Index) (s : ℂ) (line : s.re = 1) :
    ‖(T.block i).delta (signal s)‖ ≤ driftK K D * size s ^ 4 * (T.block i).price ε := by
  by_cases active : (T.block i).Active
  · exact (mom i active).drift (T.testable fin i) active kp ep small tiny line
  · rw [Block.delta_inactive (T.cell_measurable fin i) active,norm_zero]
    have h := driftK_pos (zero_lt_one.trans_le kp) D
    have p := (T.block i).price_nonneg ep
    positivity

end
end KiwiLean.R398.Arm.Transform.Stop
