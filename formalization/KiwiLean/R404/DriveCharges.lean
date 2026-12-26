import KiwiLean.R404.DriveAlarmFit
import KiwiLean.R404.DriveLarge

/-! Power estimates for the two random errors. The inner
layer cost tends to zero at fixed clipping scale. The terminal
cost has an additional cube-root term in the outer layer width. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Transform.Radial
local notation "crit" => siteLaw critical

theorem markov_cost {f : Config → ℝ} (me : Measurable f) (ok : Integrable f crit)
    (pos : ∀ ω, 0 ≤ f ω) {h : ℝ} (hp : 0 < h) :
    (crit).real {ω | h ≤ f ω} ≤ (∫ ω, f ω ∂crit) / h := by
  let E := {ω | h ≤ f ω}
  have m : MeasurableSet E := measurableSet_le measurable_const me
  have cmp (ω) : E.indicator (fun _ => h) ω ≤ f ω := by
    by_cases mem : ω ∈ E
    · rw [indicator_of_mem mem]
      exact mem
    rw [indicator_of_notMem mem]
    exact pos ω
  have e := integral_mono ((integrable_const h).indicator m) ok cmp
  rw [integral_indicator m,setIntegral_const,smul_eq_mul] at e
  exact (le_div_iff₀ hp).mpr e

def chargePart (K d ε : ℝ) (u : ℝ) := π/d*(4*K*mesh ε*u)

variable {U : Set Site} {K A M b q C : ℝ}
    (P : Plan U (radius U ^ (-q)) K A M b)

def reflectingCost (d : ℝ) (ω : Config) :=
  chargePart K d (radius U ^ (-q)) (visits P.trace (radius U ^ (-q)) ω)

variable (fin : U.Finite) (ctl : Controlled P.trace (radius U ^ (-q)) b C)
    (rp : 1 ≤ radius U) (qp : 0 < q) (cp : 0 < C)
include fin ctl rp qp cp

theorem reflected_tail (kp : 1 ≤ K) {d h : ℝ} (dp : 0 < d) (hp : 0 < h) :
    (crit).real {ω | h ≤ reflectingCost P d ω} ≤
      (π/d*(4*K*C*(1+1/q))*radius U ^ (-Transform.Stop.rate q b))/h := by
  have p := zero_lt_one.trans_le rp
  have ep : 0 < radius U ^ (-q) := by positivity
  have m := mesh_pos ep
  have loc : Reads U (reflectingCost P d) := fun ω ν he =>
    congrArg (chargePart K d (radius U ^ (-q))) (visits_local P.trace _ ω ν he)
  have nn (ω) : 0 ≤ reflectingCost P d ω := by
    unfold reflectingCost chargePart
    have := visits_nonneg P.trace ep ω
    positivity
  apply (markov_cost (finite_local_measurable fin loc) (loc.integrable fin) nn hp).trans
  apply div_le_div_of_nonneg_right _ hp.le
  unfold reflectingCost chargePart
  rw [integral_const_mul,integral_const_mul,visits_mean P.trace fin]
  have low : mesh (radius U^(-q)) ≤ (radius U^(-q))^6 :=
    pow_le_pow_of_le_one ep.le (rpow_le_one_of_one_le_of_nonpos rp (by linarith)) (by decide : 6 ≤ 10)
  have e := (mul_le_mul_of_nonneg_left low (zero_le_one.trans (budget_one rp))).trans
    (power_bound (b:=b) rp qp).2.2.2.2
  have b1 := mul_le_mul_of_nonneg_left ctl.occupation
    (by positivity : 0 ≤ π/d*(4*K*mesh (radius U^(-q))))
  have b2 := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ π/d*(4*K*C))
  linarith only [b1,b2]

theorem skipped_tail {δ h : ℝ} (dp : 0 ≤ δ) (ds : δ ≤ 1) (hp : 0 < h) :
    (crit).real {ω | h ≤ skipped P δ ω} ≤
      (3 * edgeConstant * δ^(1/3:ℝ) +
        size 1 ^ 4 * (2*C^2*(1+1/q)*radius U ^ (-Transform.Stop.rate q b)))/h := by
  have p := zero_lt_one.trans_le rp
  have loc := skipped_local P δ
  apply (markov_cost (finite_local_measurable fin loc) (loc.integrable fin)
    (skipped_nonneg P δ) hp).trans
  apply div_le_div_of_nonneg_right _ hp.le
  apply (mean_skipped P fin dp ds ctl rp (by positivity)
    (rpow_le_one_of_one_le_of_nonpos rp (by linarith)) cp).trans
  have e := mul_le_mul_of_nonneg_left (power_bound (b:=b) rp qp).2.2.2.2
    (by positivity : 0 ≤ size 1 ^ 4 * (2*C^2))
  unfold Transform.Stop.budget
  linarith only [e]

#print axioms reflected_tail
#print axioms skipped_tail

end
end KiwiLean.R404.Triangular.Drive
