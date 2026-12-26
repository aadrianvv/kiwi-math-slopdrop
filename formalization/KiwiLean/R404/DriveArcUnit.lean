import KiwiLean.R404.DriveArcContinuation
import KiwiLean.R398.ArmDisk

/-! The limiting expectation of unit interval tests belongs to the unit
interval, as seen by restricting the uniform law to digital disks. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Shadow
local notation "crit" => siteLaw critical

variable {V W B : Set Site} {ω ν : Config}

variable {g : ℕ → Set Site → Config → ℝ} {a L e : ℝ} {f : Config → ℝ}

theorem UniformMean.continuation (law : UniformMean g L)
    (read : ∀ n B, Reads B (g n B))
    (unit : ∀ n B ω, g n B ω ∈ Icc (0:ℝ) 1) : Continuation g L := by
  let V := fun n : ℕ => disk (n+2)
  have dom (n) : Domain (V n) := disk_domain (by positivity)
  have size (n : ℕ) : (n:ℝ) ≤ radius (V n) :=
    (show (n:ℝ) ≤ n+2-1 by linarith).trans (radius_disk (by linarith [Nat.cast_nonneg (α:=ℝ) n])).1
  have limit : Tendsto (fun n => ∫ ω, g n (V n) ω ∂crit) atTop (𝓝 L) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨A,u⟩ := law _ ep
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A)] with n late
    exact u n late _ (dom n) (late.trans (size n))
  exact ⟨read,unit,isClosed_Icc.mem_of_tendsto limit
    (.of_forall fun n => unit_mean (dom n).1 (read n _) (unit n _)),law⟩

#print axioms UniformMean.continuation

end Shadow

end
end KiwiLean.R404.Triangular.Drive
