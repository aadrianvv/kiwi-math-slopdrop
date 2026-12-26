import KiwiLean.R404.DrivePilot

/-! The terminal discount and the entire stopped driving signal
on a compact horizon can be read approximately from the same
finite set of disjoint increments. The readout is stable against
arbitrary perturbations within one fixed positive radius. -/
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

theorem finite_fit (T : ℕ) {h η : ℝ} (hp : 0 < h) (ηp : 0 < η) :
    ∃ (m : ℕ) (δ e u : ℝ) (F : EuclideanSpace ℝ (Fin m) → ℝ),
      0 < δ ∧ 0 < e ∧ (∀ y, F y ∈ Icc (0:ℝ) 1) ∧
      ∀ᶠ n in atTop, ∃ E : Set Config, MeasurableSet E ∧ (crit).real E < η ∧
        ∀ ω ∉ E, ∀ z : Fin m → ℝ, ∀ y : EuclideanSpace ℝ (Fin m),
          dist y (sampleGrid (P n) m δ (ω,z)) ≤ e →
          (P n).closeDriver ω (path u δ y) T h ∧
            |F y - (P n).discount ω| ≤ h + exp (-(T:ℝ)) := by
  obtain ⟨r,rp,estimate⟩ := terminal_fit (M:=M) (T:=(T:ℝ)) qp bp kp ap ak cp hp
    (by positivity : 0 < η/2)
  let u := min r h / 40
  have up : 0 < u := by unfold u;positivity
  have ep (n) : 0 < radius (U n)^(-q) := by
    have pos := ((P n).sound (P n).first).pos
    rw [(P n).sites] at pos
    positivity
  have tiny : Tendsto (fun n => mesh (radius (U n)^(-q))) atTop (𝓝 0) := by
    simpa [mesh,Function.comp_def] using ((tendsto_rpow_neg_atTop qp).comp large).pow 10
  obtain ⟨δ,dp,calm⟩ := modulus (fun n => (P n).toPlan) fin ap ep tiny T up
    (by positivity : 0 < η/2)
  obtain ⟨m,mg⟩ := exists_nat_gt ((T:ℝ)/δ)
  have wide : T ≤ line δ m := (div_lt_iff₀ dp).mp mg |>.le
  have mp : 0 < (m:ℝ) := lt_of_le_of_lt (by positivity) mg
  let e := u/m
  have eq : m*e ≤ u := by unfold e; field_simp; norm_num
  obtain ⟨d,f,pos,dr,ref⟩ := pilot m dp (by positivity : 0 ≤ (T:ℝ)) (lt_min rp hp)
  obtain ⟨R,ok⟩ := estimate d pos (dr.trans (by gcongr; exact min_le_left _ _))
  have small : Tendsto (fun n => (m*u/δ)*(2*mesh (radius (U n)^(-q))^2)) atTop (𝓝 0) := by
    simpa using ((tiny.pow 2).const_mul 2).const_mul (m*u/δ)
  let F := fun y : EuclideanSpace ℝ (Fin m) => alarmDiscount (path u δ y) (f y) T r
  refine ⟨m,δ,e,u,F,dp,by unfold e;positivity,fun y => alarmDiscount_mem _ _ _ _,?_⟩
  filter_upwards [calm,large.eventually (eventually_ge_atTop R),small.eventually_lt_const up]
    with n good big low
  obtain ⟨E,me,smallE,safe⟩ := ok _ (fin n) big (P n) (ctl n)
  refine ⟨E ∪ bad (P n).toPlan T u δ, me.union (bad_measurable _ (fin n) T u δ),
    (measureReal_union_le ..).trans_lt (by linarith only [smallE,good]),?_⟩
  intro ω clear z y near
  have bound (i) : |y i - sampleGrid (P n) m δ (ω,z) i| ≤ e := by
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le y _ i).trans near
  have c := close (P n) z dp up.le wide (fun h => clear (Or.inr h)) (y:=y) bound eq low.le
  have control : (P n).closeDriver ω (path u δ y) T (min r h/10) := by
    rw [show min r h/10 = 4*u by unfold u; ring]
    exact c
  have less {v : ℝ} (le : min r h ≤ v) : min r h/10 ≤ v/10 := by linarith
  refine ⟨fun j hj t ht l => (control j hj t ht l).trans (by linarith [min_le_right r h]),?_⟩
  exact safe ω (fun out => clear (Or.inl out)) _ _ (ref y).1
    (fun t ht => (neg_le_neg (less (min_le_left _ _))).trans ((ref y).2 t ht))
    (fun j hj t ht l => (control j hj t ht l).trans (less (min_le_left _ _)))

end Polygon
#print axioms Polygon.finite_fit

end
end KiwiLean.R404.Triangular.Drive
