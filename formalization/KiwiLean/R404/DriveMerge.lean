import KiwiLean.R404.DriveStats
import KiwiLean.R404.DriveRun

/-! The compensated product exactly encodes the
characteristic function of the weighted displacement at
the random clock. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

theorem factor_add (t x w d z e : ℝ) :
    factor (t*x) w d * factor t z e = factor t (x*w+z) (x^2*d+e) := by
  unfold factor phase
  rw [← Complex.exp_add]
  push_cast
  ring_nf

variable {U : Set Site} {ε K A M b : ℝ} (P : Plan U ε K A M b)
    (T : ℝ) (f : ℕ → P.pos → ℝ)

theorem encoded (t : ℝ) (k : ℕ) (i : P.pos) (ω : Config) :
    run P T (fun j y => t * f j y) k i ω =
      factor t (stats P T f k i ω).1 (stats P T f k i ω).2 := by
  have zero : factor t 0 0 = 1 := by simp [factor,phase]
  induction k generalizing i with
  | zero => exact zero.symm
  | succ k ih =>
    rw [run,stats]
    split
    · cases P.rule i with
      | halt => exact zero.symm
      | go _ r =>
        simp only [ih,turn,Prod.fst_add,Prod.snd_add]
        exact factor_add ..
    exact zero.symm

theorem limit_clock (tp : 0 ≤ T) (sm : ∀ k i, |f k i| ≤ 1) (ω : Config) :
    (sample P T f ω).2 ≤ T+2*mesh ε^2 := by
  have e : (P.view P.first).state.clock = 0 := by rw [P.starts];rfl
  have s := spent P T f sm U.ncard P.first ω (by rw [e];positivity)
  rw [e,sub_zero] at s
  exact s

#print axioms encoded

end
end KiwiLean.R404.Triangular.Drive
