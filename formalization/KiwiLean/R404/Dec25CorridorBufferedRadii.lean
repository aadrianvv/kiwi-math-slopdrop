import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Equipping widely overlapping observed annuli with *inner* buffered
gate rows. Distinct marked cores need not have disjoint outer annuli. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Filter Real
open scoped Topology

theorem buffered_rounding {ρ δ e:ℝ}(pos:0<ρ)(sp:0≤δ)(thin:16*δ≤ρ)
    (wide:ρ≤e)(n:ℕ):
    ∀ᶠ R:ℝ in atTop, 64*n≤⌊ρ*R⌋₊ ∧ 16*⌊δ*R⌋₊≤⌊ρ*R⌋₊ ∧
      ⌊ρ*R⌋₊≤max 1 ⌊e*R⌋₊ ∧ ⌊δ*R⌋₊+⌊ρ*R⌋₊+1≤2*⌊3*ρ*R⌋₊+1:=by
  have lim:Tendsto (fun R:ℝ=>ρ*R) atTop atTop:=
    (tendsto_const_mul_atTop_of_pos pos).mpr tendsto_id
  filter_upwards [lim.eventually (eventually_ge_atTop ((64*n:ℕ):ℝ)),eventually_gt_atTop (0:ℝ)] with R big rp
  have s:16*⌊δ*R⌋₊≤⌊ρ*R⌋₊:=by
    apply Nat.le_floor
    push_cast
    calc 16*(↑⌊δ*R⌋₊:ℝ) ≤ 16*(δ*R):=by gcongr; exact Nat.floor_le (mul_nonneg sp rp.le)
         _ ≤ ρ*R:=by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right thin rp.le
  have le:⌊ρ*R⌋₊≤⌊3*ρ*R⌋₊:=Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) rp.le)
  exact ⟨Nat.le_floor big,s,(Nat.floor_mono (mul_le_mul_of_nonneg_right wide rp.le)).trans
    (le_max_right ..),by omega⟩

#print axioms buffered_rounding
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
end
