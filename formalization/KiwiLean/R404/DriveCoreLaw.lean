import KiwiLean.R404.DriveVariableMean
import KiwiLean.R404.DrivePointed

/-! Weak convergence of the actual percolation component in
prescribed pointed charts. Neither an exploration rule nor any
analytic or probabilistic input is needed in the statement. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical

def coreMean {U : Set Site} (D : Pointed U) (G : Set ℂ → ℝ) :=
  ∫ ω, G (D.relative '' tileRegion (core U ω)) ∂crit

theorem core_law :
    ∃ R : ℝ, ∀ U : ℕ → Set Site, (∀ n, Domain (U n)) → (∀ n, R ≤ radius (U n)) →
      Tendsto (fun n => radius (U n)) atTop atTop → ∀ D : ∀ n, Pointed (U n),
      ∀ G, DomainTest G → ∃ L : ℝ, ∀ F, VariableTest F G →
        Tendsto (fun n => coreMean (D n) (F n)) atTop (𝓝 L) := by
  obtain ⟨q,p,K,C,R,qp,pp,lt,ak,cp,build⟩ := pointed_controlled
  refine ⟨R,?_⟩
  intro U dom big large D G g
  choose E u tip unit near matchEq using fun n => tip_match (dom n) (D n)
  choose P ctl eq using fun n => build _ (dom n) (big n) (E n) (tip n)
  have lim : Tendsto u atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) near
    simpa using ((tendsto_rpow_neg_atTop holder_pos).comp large).const_mul tileConstant
  have mp : 0 ≤ ringBudget p := (by norm_num : (0:ℝ) ≤ 6).trans (le_max_left _ _)
  have ap : (0:ℝ) ≤ 3072 := by norm_num
  have kp : 1 ≤ K := le_trans (by norm_num) ak
  have bp := ringExponent_pos pp lt
  obtain ⟨L,limit⟩ := domain_mean P dom mp ctl large qp bp kp ap ak cp g
  refine ⟨L,?_⟩
  intro F f
  have tiny : Tendsto (fun n => radius (U n)^(-q)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop qp).comp large
  have ep (n) : 0 < radius (U n)^(-q) := rpow_pos_of_pos (D n).toDiskMap.pos _
  have close := (f.rotate unit lim).distance g P dom ap mp bp large ep tiny
  have same (n) : coreMean (D n) (F n) =
      domainMean (P n) (fun S => F n (turnSet (u n) S)) := by
    simp_rw [coreMean,domainMean,ChartPlan.valueAt,ChartPlan.actualCore,eq n,matchEq n]
  exact (limit.congr_dist close).congr (fun n => (same n).symm)

#print axioms core_law

end
end KiwiLean.R404.Triangular.Drive
