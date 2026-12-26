import KiwiLean.R404.DriveTracking

/-! Bracket the first approach of the comparison process to
the outer endpoint by two physical clocks. The lower bound uses
the wider physical layer, and the upper bound uses the terminal cut. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

def arrivals (a f : ℝ → ℝ) (T r : ℝ) :=
  {t ∈ Icc 0 T | 2*π-(a t + f t) ≤ 2*r}

def alarmDiscount (a f : ℝ → ℝ) (T r : ℝ) :=
  sSup (insert 0 ((fun t => exp (-t)) '' arrivals a f T r))

namespace ChartPlan
variable {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b) (ω : Config)

theorem locate {t : ℝ} (tp : 0 ≤ t) (k : ℕ) (late : t < clock P ω k) :
    ∃ j < k, t ∈ Icc (clock P ω j) (clock P ω (j+1)) := by
  induction k with
  | zero => rw [clock_zero] at late;exact (tp.not_gt late).elim
  | succ k ih =>
    rcases lt_or_ge t (clock P ω k) with lt|le
    · obtain ⟨j,hj,h⟩ := ih lt
      exact ⟨j,hj.trans (Nat.lt_succ_self _),h⟩
    exact ⟨k,Nat.lt_succ_self _,le,late.le⟩

variable {a f : ℝ → ℝ} {d T r : ℝ} (h : Tracks P ω a f d T r)
include h

theorem before_arrival (dr : d ≤ r) (rp : 0 ≤ r) {t : ℝ} (mem : t ∈ arrivals a f T r) :
    clock P ω (layerHit P.toPlan (3*r) ω) ≤ t := by
  by_contra! late
  obtain ⟨j,hj,hv⟩ := locate P ω mem.1.1 _ late
  have cmp : layerHit P.toPlan (3*r) ω ≤ layerHit P.toPlan d ω := by
    rcases hit_spec P.toPlan d ω with eq|low
    · exact hit_le P.toPlan (.inl eq)
    exact hit_le P.toPlan (.inr (by linarith))
  have gap := (abs_le.mp (h j (hj.le.trans cmp) t hv mem.1.2)).2
  exact hj.not_ge (hit_le P.toPlan (.inr (by linarith only [gap,mem.2])))

theorem by_terminal (fin : U.Finite) (dr : d ≤ r) (er : ε ≤ r) (cut : T < log (radius U)/2)
    (early : clock P ω U.ncard ≤ T) :
    clock P ω (layerHit P.toPlan d ω) ∈ arrivals a f T r := by
  let k := layerHit P.toPlan d ω
  have small : clock P ω k ≤ T := (clock_mono P ω (hit_bound P.toPlan d ω)).trans early
  have near : 2*π-theta P.toPlan ω k ≤ r := by
    rcases hit_spec P.toPlan d ω with eq|low
    · unfold k
      rw [eq]
      rcases P.toPlan.cut fin ω with late|stop
      · exact ((early.trans_lt cut).not_ge late).elim
      exact stop.1.trans er
    exact low.trans dr
  have gap := (abs_le.mp (h k le_rfl _ (left_mem_Icc.mpr
    (clock_mono P ω (Nat.le_succ k))) small)).1
  change clock P ω k ∈ arrivals a f T r
  exact ⟨⟨(clock_zero P ω).symm.trans_le (clock_mono P ω (Nat.zero_le k)),small⟩,
    by linarith only [gap,near]⟩

end ChartPlan
#print axioms ChartPlan.by_terminal

end
end KiwiLean.R404.Triangular.Drive
