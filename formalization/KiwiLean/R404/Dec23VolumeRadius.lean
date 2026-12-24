import KiwiLean.R404.TriangularShell
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Exact correspondence between each integer size and the physical radius. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real
open scoped Topology
def volumeRadius (n:ℕ):ℝ:=(n:ℝ)^(1/volumeExponent)
def massInnerIndex (h n:ℕ):ℕ:=⌊volumeRadius n/(8*(h:ℝ))⌋₊
def massOuterIndex (h n:ℕ):ℕ:=⌈(h:ℝ)*volumeRadius n⌉₊

theorem volumeRadius_tendsto:Tendsto volumeRadius atTop atTop:=
  (tendsto_rpow_atTop (by norm_num [volumeExponent]:(0:ℝ)<1/volumeExponent)).comp tendsto_natCast_atTop_atTop
theorem volumeRadius_pos {n:ℕ}(np:0<n):0<volumeRadius n:=Real.rpow_pos_of_pos (Nat.cast_pos.mpr np) _
theorem volumeRadius_arm_cancel {n:ℕ}(np:0<n):(n:ℝ)^(5/91:ℝ)*(volumeRadius n)^(-armExponent)=1:=by
  dsimp only [volumeRadius];rw [←Real.rpow_mul (Nat.cast_nonneg _),←Real.rpow_add (Nat.cast_pos.mpr np)]
  norm_num [armExponent,volumeExponent]
end KiwiLean.R404.Triangular.RecordCross
end
