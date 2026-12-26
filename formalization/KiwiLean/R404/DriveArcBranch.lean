import KiwiLean.R404.DriveArcIterate

/-! Product convergence of any exterior statistic with any convergent
test applied inside the corresponding retained component. -/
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

theorem Continuation.branch (law : Continuation g L)
    {U Y : ℕ → Set Site} (dom : ∀ n, Domain (U n))
    (large : Tendsto (fun n => radius (U n)) atTop atTop)
    (sep : ∀ᶠ n in atTop, Disjoint (U n) (Y n))
    {h : ℕ → Config → ℝ} (ext : ∀ᶠ n in atTop, Exterior (U n) (Y n) (h n))
    (unit : ∀ n ω, h n ω ∈ Icc (0:ℝ) 1)
    (lim : Tendsto (fun n => ∫ ω, h n ω ∂crit) atTop (𝓝 a)) :
    Tendsto (fun n => ∫ ω, h n ω * g n (region (U n) (Y n) ω) ω ∂crit)
      atTop (𝓝 (a*L)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have hp := half_pos ep
  obtain ⟨R,u⟩ := law.cost hp
  filter_upwards [sep,ext,large.eventually (eventually_ge_atTop R),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R),
    Metric.tendsto_nhds.mp (lim.mul_const L) _ hp] with n separate outer big late close
  exact (dist_triangle ..).trans_lt ((add_lt_add_of_le_of_lt
    (u n late _ _ (dom n) big separate _ outer (unit n)) close).trans_eq (add_halves ε))

theorem future_exterior (F : (Set Site → Set Site) → ℝ) (V W : Set Site) :
    Exterior V W (fun ω => F (fun A => future V (A ∩ W) ω)) := by
  intro ω ν he
  apply congrArg F
  funext A
  exact future_stable (W:=W) (V:=V) (ω:=ω) (ν:=ν) inter_subset_right fun _ m out => he _ m fun h => out (Walk.target_mem h)

#print axioms Continuation.branch
#print axioms future_exterior

end Shadow

end
end KiwiLean.R404.Triangular.Drive
