import KiwiLean.R398.PeelInverse

/-!
# Interpolating the two ball bounds

The arbitrary interior ball and the depth ball yield complementary
slope estimates. Optimizing at h = (ρ/M)^(1/1024) removes the
unknown depth and gives an integrable power of ρ.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Distortion
open scoped Topology
noncomputable section

def holder : ℝ := 1/1024

theorem holder_pos : 0 < holder := by norm_num [holder]

theorem interpolate {d ρ h M : ℝ} (dn : 0 ≤ d) (rp : 0 < ρ) (hp : 0 < h) (mp : 0 < M)
    (left : d*ρ ≤ 1024*h) (right : d*(M*h^(1024:ℝ)) ≤ 1024*h) :
    d ≤ 1024 * M^(-holder) * ρ^(holder-1) := by
  let t := (ρ/M)^holder
  have tp : 0 < t := rpow_pos_of_pos (div_pos rp mp) _
  have power : t^(1024:ℝ) = ρ/M := by
    rw [show t = (ρ/M)^holder from rfl,← rpow_mul (by positivity),
      show holder*1024=1 by norm_num [holder],rpow_one]
  have opt : d * ρ ≤ 1024*t := by
    rcases le_total h t with lt|gt
    · linarith only [left,lt]
    have cmp := rpow_le_rpow tp.le gt (by norm_num : (0:ℝ) ≤ 1024-1)
    rw [rpow_sub_one tp.ne',power,rpow_sub_one hp.ne'] at cmp
    calc
      d*ρ = d*M*(ρ/M/t)*t := by field_simp
      _ ≤ d*M*(h^(1024:ℝ)/h)*t := by gcongr
      _ = (d*(M*h^(1024:ℝ))/h)*t := by ring
      _ ≤ 1024*t := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr right) tp.le
  calc
    d ≤ 1024*t/ρ := (le_div_iff₀ rp).mpr opt
    _ = _ := by
      rw [show t = (ρ/M)^holder from rfl,div_rpow rp.le mp.le,rpow_neg mp.le,
        rpow_sub_one rp.ne']
      ring

namespace DiskMap

variable {V : Set Site} (D : DiskMap V)

theorem slope {z : ℂ} {ρ : ℝ} (rp : 0 < ρ) (inside : ball z ρ ⊆ tileRegion V) :
    ‖deriv D.project z‖ ≤ 1024 * (radius V/1024)^(-holder) * ρ^(holder-1) := by
  have mem := inside (mem_ball_self rp)
  have dp := D.depth_pos mem
  have mp : 0 < radius V / 1024 := div_pos D.pos (by norm_num)
  exact interpolate (norm_nonneg _) rp dp mp (D.upper_slope rp inside)
    (D.upper_slope (mul_pos mp (rpow_pos_of_pos dp _)) (D.lower_ball mem))

end DiskMap
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
