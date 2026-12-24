import KiwiLean.R404.Dec23FixedCartesianDeck
import KiwiLean.R404.TriangularReservoirModerate

/-! The two floored axial windows are contained in fixed Euclidean
frames at every positive real mesh. The finite full-GPS stencil hence
does not require a separate containment estimate for any mesh sequence. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Real KiwiLean.R398.Arm Pivotal

theorem reservoir_scaled_norm {a R : ℝ} (a0 : 0≤a) (rp : 0<R) {z : Site}
    (h : z ∈ reservoirCore 0 ⌊a*R⌋₊) : ‖scaledEquilateral R z‖ ≤ a/10 := by
  have b : latticeDist 0 z * 20 ≤ ⌊a*R⌋₊ :=
    (Nat.le_div_iff_mul_le (by decide : 0<20)).mp (mem_reservoirCore.mp h)
  have d : (latticeDist 0 z:ℝ) * 20 ≤ a*R :=
    (show (latticeDist 0 z:ℝ) * 20 ≤ (⌊a*R⌋₊:ℝ) by exact_mod_cast b).trans
      (Nat.floor_le (mul_nonneg a0 rp.le))
  refine (scaled_norm_of_lattice_radius rp z).trans ((div_le_iff₀ rp).mpr ?_)
  linarith only [d]

#print axioms reservoir_scaled_norm
end KiwiLean.R404.Triangular.RecordCross
end
