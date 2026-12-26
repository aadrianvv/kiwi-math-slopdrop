import KiwiLean.R404.DriveReadout
import KiwiLean.R404.DriveFiniteFit

/-! A common finite observation controls both the terminal
discount and the full stopped driving signal on each compact
horizon. The estimates hold for every small perturbation of the
observation, which will allow continuous tests of its law. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

namespace Polygon
local notation "crit" => siteLaw critical

variable {U : ℕ → Set Site} {K A M b q C : ℝ}
    (P : ∀ n, ChartPlan (U n) (radius (U n) ^ (-q)) K A M b)
    (fin : ∀ n, (U n).Finite)
    (ctl : ∀ n, Controlled (P n).toPlan.trace (radius (U n) ^ (-q)) b C)
    (large : Tendsto (fun n => radius (U n)) atTop atTop)
    (qp : 0 < q) (bp : 0 < b) (kp : 1 ≤ K) (ap : 0 ≤ A) (ak : A ≤ K) (cp : 0 < C)
include fin ctl large qp bp kp ap ak cp

theorem signals (T : ℕ) {h η : ℝ} (hp : 0 < h) (ηp : 0 < η) :
    ∃ (m : ℕ) (δ e : ℝ) (F : EuclideanSpace ℝ (Fin m) → ℝ)
      (a : EuclideanSpace ℝ (Fin m) → ℝ → ℝ), 0 < δ ∧ 0 < e ∧
      ∀ᶠ n in atTop, ∃ E : Set Config, MeasurableSet E ∧ (crit).real E < η ∧
        ∀ ω ∉ E, ∀ z : Fin m → ℝ, ∀ y : EuclideanSpace ℝ (Fin m),
          dist y (sampleGrid (P n) m δ (ω,z)) ≤ e →
          |F y - (P n).discount ω| ≤ h ∧
          ∀ t ∈ Icc (0:ℝ) T, |a y t - (P n).stopped ω t| ≤ h := by
  have ep (n) : 0 < radius (U n)^(-q) := by
    have pos := ((P n).sound (P n).first).pos
    rw [(P n).sites] at pos
    positivity
  have tiny : Tendsto (fun n => mesh (radius (U n)^(-q))) atTop (𝓝 0) := by
    simpa [mesh,Function.comp_def] using ((tendsto_rpow_neg_atTop qp).comp large).pow 10
  have cost : 0 < η/2 := by positivity
  obtain ⟨b₀,pos,calm⟩ := modulus (fun n => (P n).toPlan) fin ap ep tiny T
    (by positivity : 0 < h/4) cost
  let l := min (h/4) (b₀*exp (-(T:ℝ))/4)
  have lp : 0 < l := by unfold l;positivity
  have lh : l ≤ h/4 := min_le_left _ _
  have lt : 2*(2*l)/exp (-(T:ℝ)) ≤ b₀ :=
    (div_le_iff₀ (exp_pos _)).mpr (by
      have r : l ≤ b₀*exp (-(T:ℝ))/4 := min_le_right _ _
      linarith only [r])
  obtain ⟨j,hj⟩ := exists_nat_gt (-log l)
  let N := max T j
  have tn : (T:ℝ) ≤ N := by exact_mod_cast (le_max_left T j)
  have jn : (j:ℝ) ≤ N := by exact_mod_cast (le_max_right T j)
  have quiet : exp (-(N:ℝ)) ≤ l := by
    rw [← log_le_log_iff (exp_pos _) lp,log_exp]
    linarith only [hj,jn]
  obtain ⟨m,δ,e,u,F,dp,pe,_,fit⟩ := finite_fit P fin ctl large qp bp kp ap ak cp N lp cost
  let a := fun (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) =>
    path u δ y (min t (early (F y) (2*l)))
  refine ⟨m,δ,e,F,a,dp,pe,?_⟩
  have small : Tendsto (fun n => 2*mesh (radius (U n)^(-q))^2) atTop (𝓝 0) := by
    simpa using (tiny.pow 2).const_mul 2
  filter_upwards [fit,calm,small.eventually_lt_const pos] with n ok good meshCost
  obtain ⟨E,me,smallE,safe⟩ := ok
  refine ⟨E ∪ bad (P n).toPlan T (h/4) b₀, me.union (bad_measurable _ (fin n) T (h/4) b₀),
    (measureReal_union_le ..).trans_lt (by linarith only [smallE,good]),?_⟩
  intro ω clear z y near
  obtain ⟨close,bound⟩ := safe ω (fun out => clear (Or.inl out)) z y near
  have exactClock := bound.trans (by linarith only [quiet] : l + exp (-(N:ℝ)) ≤ 2*l)
  refine ⟨exactClock.trans (by linarith),?_⟩
  intro t ht
  exact ((P n).readout ω tn close exactClock
    (show ω ∉ bad (P n).toPlan T (h/4) b₀ from fun out => clear (Or.inr out)) lt meshCost.le ht).trans
      (by linarith)

end Polygon
#print axioms Polygon.signals

end
end KiwiLean.R404.Triangular.Drive
