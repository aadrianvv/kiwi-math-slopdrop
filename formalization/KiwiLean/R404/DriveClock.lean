import KiwiLean.R404.DriveSlice

/-! The sampled clock agrees with the clock stopped at the true
terminal domain, up to one mesh overshoot. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

variable {U : Set Site} {ε K A M b : ℝ} (P : Plan U ε K A M b) (ω : Config)

def time (j : ℕ) := (P.view (P.stage j ω)).state.clock

theorem time_mono : Monotone (time P ω) := by
  apply monotone_nat_of_le_succ
  intro j
  unfold time
  rw [P.step]
  cases P.rule (P.stage j ω) with
  | halt => exact le_rfl
  | go _ r => exact sub_nonneg.mp (r.kinetic ω).jump.elapsed

theorem time_constant (j : ℕ) {cut} (stop : P.rule (P.stage j ω) = .halt cut) (k : ℕ) :
    time P ω (j+k) = time P ω j := by
  have eq : P.stage (j+k) ω = P.stage j ω := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc,P.step,ih,stop]
      rfl
  rw [time,eq,time]

theorem stopped_time (s : ℝ) (j k : ℕ) :
    let a := time P ω j + (stats P s (fun _ _ => 1) k (P.stage j ω) ω).2
    min s (time P ω (j+k)) ≤ a ∧ a ≤ time P ω (j+k) := by
  induction k generalizing j with
  | zero => simp [stats]
  | succ k ih =>
    by_cases hz : (P.view (P.stage j ω)).state.clock < s
    · cases active : P.rule (P.stage j ω) with
      | halt =>
        simp [stats,hz,active,time_constant P ω j active]
      | go _ r =>
        have e := ih (j+1)
        have d : P.stage (j+1) ω = r.dest ω := by rw [P.step,active];rfl
        have dt : time P ω j + step r ω = time P ω (j+1) := by
          unfold time step
          rw [d]
          simp only [Function.comp_apply,dt]
          ring
        rw [show j+1+k = j+(k+1) by omega,d] at e
        simpa only [stats,hz,ite_true,active,Prod.snd_add,one_pow,one_mul,← add_assoc,dt] using e
    simpa [stats,hz] using And.intro
      ((min_le_left s (time P ω (j+(k+1)))).trans (show s ≤ time P ω j from le_of_not_gt hz))
      (time_mono P ω (Nat.le_add_right j (k+1)))

theorem used_bounds {s : ℝ} (sp : 0 ≤ s) :
    min s (time P ω U.ncard) ≤ used P ω s ∧
    used P ω s ≤ min s (time P ω U.ncard) + 2*mesh ε^2 := by
  have zero : time P ω 0 = 0 := by rw [time,Plan.stage,P.starts];rfl
  have e := stopped_time P ω s 0 U.ncard
  simp only [zero,zero_add,Plan.stage] at e
  have l := limit_clock P s (fun _ _ => 1) sp (by simp) ω
  rw [← min_add_add_right]
  exact ⟨e.1,le_min l (e.2.trans (le_add_of_nonneg_right (by positivity)))⟩

#print axioms used_bounds

end
end KiwiLean.R404.Triangular.Drive
