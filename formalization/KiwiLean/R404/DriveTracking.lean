import KiwiLean.R404.DriveIteration

/-! Uniform angular tracking from a driver approximation on a
bounded time horizon. The estimate includes a step straddling
the horizon and holds also at the first near hit. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

namespace ChartPlan
variable {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b) (ω : Config)

def closeDriver (a : ℝ → ℝ) (T ρ : ℝ) :=
  ∀ j ≤ U.ncard, ∀ v ∈ Icc (clock P ω j) (clock P ω (j+1)),
    v ≤ T → |a v - start P ω j| ≤ ρ

def angleError (d T ρ : ℝ) :=
  ρ + π/d*(2*mesh ε^2) + slack d ρ (mesh ε) K +
    penalty d (mesh ε) A T (4*K*mesh ε*visits P.toPlan.trace ε ω)

def Tracks (a f : ℝ → ℝ) (d T r : ℝ) :=
  ∀ j ≤ layerHit P.toPlan d ω, ∀ v ∈ Icc (clock P ω j) (clock P ω (j+1)),
    v ≤ T → |a v + f v - theta P.toPlan ω j| ≤ r

theorem tracks {d T ρ r : ℝ} {a f : ℝ → ℝ} (h : Reference d T a f)
    (dp : 0 < d) (ds : d ≤ 1/4) (ep : 0 < ε) (kp : 1 ≤ K) (ap : 0 ≤ A) (ak : A ≤ K)
    (thin : 2*K*mesh ε ≤ d/10) (rp : 0 ≤ ρ) (low : ∀ t ∈ Icc 0 T, -ρ ≤ a t + f t)
    (near : closeDriver P ω a T ρ) (paid : angleError P ω d T ρ ≤ r) :
    Tracks P ω a f d T r := by
  intro j hj v hv vt
  have bound := hj.trans (hit_bound P.toPlan d ω)
  have old := hv.1.trans vt
  have prev := order_chain P ω h dp ds ep kp ap ak thin rp low hj old
    (fun i hi x hx => near i (hi.le.trans bound) x hx
      (hx.2.trans ((clock_mono P ω hi).trans old)))
  have sp := (clock_zero P ω).symm.trans_le (clock_mono P ω (Nat.zero_le j))
  have dl : d ≤ π := by linarith [Real.two_le_pi]
  have dur : v - clock P ω j ≤ 2*mesh ε^2 :=
    (sub_le_sub hv.2 (le_refl _)).trans (duration_bounds P ω j).2
  have osc := (h.bound dp dl sp hv.1 vt).trans
    (mul_le_mul_of_nonneg_left dur (by positivity))
  have local_bound := near j bound v hv vt
  apply le_trans _ paid
  apply abs_le.mpr
  unfold angleError
  unfold lagGap lag at prev
  constructor <;> linarith only [(abs_le.mp prev).1,(abs_le.mp prev).2,
    (abs_le.mp local_bound).1,(abs_le.mp local_bound).2,(abs_le.mp osc).1,(abs_le.mp osc).2]

end ChartPlan
#print axioms ChartPlan.tracks

end
end KiwiLean.R404.Triangular.Drive
