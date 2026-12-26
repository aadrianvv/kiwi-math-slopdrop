import KiwiLean.R033.DoubleShellGeometric
import KiwiLean.R033.CappedExhaust

/-! Summing the cost of expanding caps gives uniform control after division by the square of the window price. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem cap_geometric_error {f : ℕ → ℝ} {a B r : ℝ} (rp : 0 ≤ r) (ru : r < 1)
    (step : ∀ n : ℕ, f (n+1) ≤ f n + B * r^n) (lim : Tendsto f atTop (𝓝 a)) (n : ℕ) :
    a ≤ f n + B / (1-r) * r^n := by
  let g := fun k : ℕ => f k + B / (1-r) * r^k
  have dec : Antitone g := by
    apply antitone_nat_of_succ_le
    intro k
    unfold g
    refine (add_le_add (step k) le_rfl).trans_eq ?_
    have nz : 0 < 1-r := sub_pos.mpr ru
    rw [pow_succ]
    field_simp
    ring
  have gl : Tendsto g atTop (𝓝 a) := by
    simpa only [mul_zero,add_zero] using lim.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one rp ru).const_mul (B/(1-r)))
  exact le_of_tendsto gl (eventually_atTop.2 ⟨n,fun _ h => dec h⟩)

theorem double_uniform_cap (F : FBM.{0} (1/2)) (G : PathLaw stationary) :
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ {l : ℝ} {K : ℕ}, l ≤ reverseClock 0 1 →
      reverseClock 0 K ≤ l →
      let P := (doubleMeasure F G K).real (doublePass F G l K)
      let Z := (exteriorPrice F l K 0)^2
      P/Z ≤ cappedMass F G l K n / Z + ε := by
  intro ε ep
  obtain ⟨B,_,step⟩ := double_shell_geometric F G
  let r := exp (-1)
  have rp : 0 ≤ r := (exp_pos _).le
  have ru : r < 1 := exp_lt_one_iff.mpr (by norm_num)
  have lim : Tendsto (fun n : ℕ => B/(1-r) * r^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one rp ru).const_mul (B/(1-r))
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds ep)).exists
  refine ⟨n,?_⟩
  intro l K wide cover P Z
  have pos : 0 < exteriorPrice F l K 0 := reverseWindow_mass F wide cover continuous_const
    (fun _ _ => le_rfl)
  have zp : 0 < Z := pow_pos pos _
  have inc (j : ℕ) : cappedMass F G l K ((j+1 : ℕ) : ℝ) / Z ≤
      cappedMass F G l K j / Z + B*r^j := by
    rw [div_le_iff₀ zp,add_mul,div_mul_cancel₀ _ zp.ne']
    exact step wide cover j
  exact (cap_geometric_error rp ru inc ((capped_exhaust F G l K).div_const Z) n).trans
    (add_le_add le_rfl (le_of_lt hn))

#print axioms double_uniform_cap
end KiwiLean.R033
