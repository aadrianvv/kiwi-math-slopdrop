import KiwiLean.R404.DriveRun
import KiwiLean.R404.DriveBackward

/-! The compensated characteristic functional has expectation
within a linear mesh error of one for an arbitrary bounded
position-dependent frequency. The bound is independent of the
tree height. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "μ" => siteLaw critical
variable {U : Set Site} {ε K A M b L C : ℝ} (P : Plan U ε K A M b)
    (T : ℝ) (f : ℕ → P.pos → ℝ)

theorem adaptive (h : Control L A C ε) (small : ∀ k i, |f k i| ≤ L) (k : ℕ) (i : P.pos) :
    ‖(∫ ω, run P T f k i ω ∂μ) - 1‖ ≤ charge L C * mesh ε * reserve L T (P.view i).state.clock := by
  have trivial (j : P.pos) :
      ‖(∫ _ : Config, (1:ℂ) ∂μ) - 1‖ ≤ charge L C * mesh ε * reserve L T (P.view j).state.clock := by
    rw [integral_const,probReal_univ,one_smul,sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg (charge_nn h.lp h.cp) h.pos.le) (reserve_nn ..)
  induction k generalizing i with
  | zero => exact trivial i
  | succ k ih =>
    by_cases early : (P.view i).state.clock < T
    · cases active : P.rule i with
      | halt =>
        simp only [run,ite_eq_left early,active]
        exact trivial i
      | go _ r =>
        rw [go P T f early r active]
        exact backward r h (small k i) early (fun j => ∫ ω, run P T f k j ω ∂μ) ih
    simp only [run,ite_eq_right early]
    exact trivial i

theorem start (h : Control L A C ε) (small : ∀ k i, |f k i| ≤ L) :
    ‖(∫ ω, run P T f U.ncard P.first ω ∂μ) - 1‖ ≤
      charge L C * mesh ε * reserve L T 0 := by
  have a := adaptive P T f h small U.ncard P.first
  rw [P.starts] at a
  exact a

#print axioms start

end
end KiwiLean.R404.Triangular.Drive
