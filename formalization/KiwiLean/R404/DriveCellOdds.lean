import KiwiLean.R404.RingRoughFreeResult

/-! For a slowly decreasing sequence even meshes can be omitted from
the arithmetic mean. This permits exactly centered rhombi throughout
the boundary-trace criterion. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {f : ℕ → ℝ} {a : ℝ}

def odd (k : ℕ) := 2*k+1

theorem slow_odd (h : Slow f) : Slow (fun k => f (odd k)) := by
  intro ε ep
  obtain ⟨K,u⟩ := h ε ep
  refine ⟨K,?_⟩
  intro n big t small
  change f (odd n) ≤ f (odd (n+t)) + ε
  rw [show odd (n+t) = odd n + 2*t from by unfold odd;omega]
  exact u _ (by unfold odd;omega) _ (by rw [mul_assoc];unfold odd;omega)

theorem odd_limit (h : Slow f) (avg : Mean (fun k => f (odd k)) a) :
    Tendsto f atTop (𝓝 a) := by
  have lim := (slow_odd h).limit avg
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨K,step⟩ := h _ (half_pos ep)
  obtain ⟨N,ok⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp lim _ (half_pos ep))
  filter_upwards [eventually_ge_atTop (2*(K+N+1))] with n big
  have lo := ok ((n-1)/2) (by omega)
  have hi := ok (n/2) (by omega)
  have lower : odd ((n-1)/2) ≤ n := by unfold odd;omega
  have upper : n ≤ odd (n/2) := by unfold odd;omega
  have short {x : ℕ} (u : x ≤ 1) : x*K ≤ K := by simpa using Nat.mul_le_mul_right K u
  have b := step (odd ((n-1)/2)) (by unfold odd;omega) (n-odd ((n-1)/2))
    ((short (by unfold odd;omega)).trans (by unfold odd;omega))
  have c := step n (by omega) (odd (n/2)-n)
    ((short (by unfold odd;omega)).trans (by omega))
  rw [Nat.add_sub_of_le lower] at b
  rw [Nat.add_sub_of_le upper] at c
  rw [Real.dist_eq,abs_lt] at lo hi ⊢
  constructor <;> linarith

#print axioms odd_limit

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
