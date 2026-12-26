import KiwiLean.R033.SecondTerminalBound

/-! A vanishing error threshold controlling both independent experiments at once. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

def twinError (F : FBM (1/2)) (n : ℕ) (μ K : ℝ) (z : TwinEnd F) :=
  max (secondError F n μ K z.1) (secondError F n μ K z.2)

theorem twin_budget (F : FBM.{0} (1/2)) {W : ℕ → Measure (Fin 3 → DyadicWorld F)}
    [∀ n, IsProbabilityMeasure (W n)] {d : ℕ → ℕ} (big : Tendsto d atTop atTop)
    (μ K : ℝ) (tail : ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ Tendsto
      (fun n => (W n).real {z | b n ≤ wholeRightError F (d n) K z}) atTop (𝓝 0)) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ Tendsto
      (fun n => ((W n).prod (W n)).real {z | b n ≤ twinError F (d n) μ K z})
      atTop (𝓝 0) := by
  obtain ⟨b,bt,lim⟩ := tail
  have sm : Tendsto (fun n => |μ| * 2 / sqrt (terminalScale (d n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (terminalScale_tendsto.comp big))
  have small := lim.add lim
  rw [zero_add] at small
  refine ⟨fun n => b n + |μ| * 2 / sqrt (terminalScale (d n)),by simpa only [zero_add] using bt.add sm,?_⟩
  refine squeeze_zero (fun _ => measureReal_nonneg) ?_ small
  intro n
  let A := {z | b n ≤ wholeRightError F (d n) K z}
  have eq : {z | b n + |μ| * 2 / sqrt (terminalScale (d n)) ≤ twinError F (d n) μ K z} =
      (A ×ˢ univ) ∪ (univ ×ˢ A) := by
    ext z
    simp [twinError,secondError,A,le_max_iff]
  rw [eq]
  refine (measureReal_union_le ..).trans_eq ?_
  rw [measureReal_prod_prod,measureReal_prod_prod,probReal_univ,mul_one,one_mul]

#print axioms twin_budget
end KiwiLean.R033
