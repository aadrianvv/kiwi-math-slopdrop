import KiwiLean.R404.DriveTip

/-! The observed signals in disjoint windows are differences of one
stopped driver and one stopped clock, path by path. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

variable {U : Set Site} {ε K A M b : ℝ} (P : Plan U ε K A M b)

def used (ω : Config) (s : ℝ) := (sample P s (fun _ _ => 1) ω).2

theorem after (s : ℝ) (k : ℕ) {y : P.pos} (ω : Config)
    (late : s ≤ (P.view y).state.clock) : stats P s (fun _ _ => 1) k y ω = 0 := by
  cases k <;> simp [stats,late.not_gt]

theorem slice_stats {s t T : ℝ} (st : s ≤ t) (tt : t ≤ T) (k : ℕ) (y : P.pos) (ω : Config) :
    stats P T (window P s t) k y ω =
      stats P t (fun _ _ => 1) k y ω - stats P s (fun _ _ => 1) k y ω := by
  induction k generalizing y with
  | zero => simp [stats]
  | succ k ih =>
    by_cases hz : (P.view y).state.clock < T
    · cases active : P.rule y with
      | halt =>
        by_cases hs : (P.view y).state.clock < s <;>
          by_cases ht : (P.view y).state.clock < t <;> simp [stats,hz,active,hs,ht]
      | go _ r =>
        by_cases hs : (P.view y).state.clock < s
        · have miss : (P.view y).state.clock ∉ Ico s t := fun ht => hs.not_ge ht.1
          simp [stats,hz,hs,hs.trans_le st,active,window,miss,ih]
        by_cases ht : (P.view y).state.clock < t
        · have mem : (P.view y).state.clock ∈ Ico s t := ⟨le_of_not_gt hs,ht⟩
          have skip := after P s k (y:=r.dest ω) ω
            (mem.1.trans (sub_nonneg.mp (r.kinetic ω).jump.elapsed))
          simp [stats,hz,hs,ht,active,window,mem,ih,skip]
        have miss : (P.view y).state.clock ∉ Ico s t := fun a => ht a.2
        have endpt : t ≤ (P.view (r.dest ω)).state.clock :=
          (le_of_not_gt ht).trans (sub_nonneg.mp (r.kinetic ω).jump.elapsed)
        simp [stats,hz,hs,ht,active,window,miss,ih,after P t k ω endpt,
          after P s k ω (st.trans endpt)]
    have late := tt.trans (le_of_not_gt hz)
    simp [stats,hz,late.not_gt,(st.trans late).not_gt]

theorem slice {s t T : ℝ} (st : s ≤ t) (tt : t ≤ T) (ω : Config) :
    sample P T (window P s t) ω =
      (driver P ω t - driver P ω s,used P ω t - used P ω s) :=
  slice_stats P st tt U.ncard P.first ω

#print axioms slice

end
end KiwiLean.R404.Triangular.Drive
