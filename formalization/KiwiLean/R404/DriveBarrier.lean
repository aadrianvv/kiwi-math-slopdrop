import KiwiLean.R404.DriveSuper
import KiwiLean.R404.DrivePeak

/-! A clock-dependent exponential barrier for the event of ever
reaching a level during a time interval. No charges arise from rounds
started outside the interval. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical
variable {U : Set Site} {ε K A M b a v : ℝ} (P : Plan U ε K A M b) (s t : ℝ)
    {i : P.pos} (r : Round P.view i ε K A)

def barrier (a s t u x h : ℝ) :=
  Real.exp (-a*h + 32*a^2*max 0 (t+2*u^2-max x s))

theorem barrier_trivial {h : ℝ} (ap : 1 ≤ a) (hp : h ≤ 0) (u x : ℝ) :
    1 ≤ barrier a s t u x h := by
  apply Real.one_le_exp
  exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) hp)
    (mul_nonneg (by positivity) (le_max_left _ _))

def coupon (a v : ℝ) (k : ℕ) (ω : Config) :=
  Real.exp (a*v*window P s t k i*r.tip ω - 32*a^2*window P s t k i*step r ω)

theorem coupon_mean (h : Fine A a ε) (vp : |v| ≤ 1) (k : ℕ) :
    (∫ ω, coupon P s t r a v k ω ∂crit) ≤ 1 := by
  by_cases mem : (P.view i).state.clock ∈ Ico s t
  · simpa only [coupon,window,ite_eq_left mem,mul_one] using tilt_integral r h vp
  simp [coupon,window,mem]

theorem coupon_step (a v h : ℝ) (k : ℕ) (ω : Config) :
    barrier a s t (mesh ε) (P.view (r.dest ω)).state.clock
      (h-v*window P s t k i*r.tip ω) ≤
    coupon P s t r a v k ω * barrier a s t (mesh ε) (P.view i).state.clock h := by
  have d := (r.kinetic ω).jump
  have debit : window P s t k i ^ 2 * step r ω +
      max 0 (t+2*mesh ε^2-max (P.view (r.dest ω)).state.clock s) ≤
      max 0 (t+2*mesh ε^2-max (P.view i).state.clock s) :=
    clock_ineq (sub_nonneg.mp d.elapsed) d.tick
  have same : window P s t k i ^ 2 = window P s t k i := by
    unfold window
    split <;> simp
  rw [same] at debit
  unfold barrier coupon
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left debit (sq_nonneg a)]

#print axioms coupon_step

end
end KiwiLean.R404.Triangular.Drive
