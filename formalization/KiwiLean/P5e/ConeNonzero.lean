import KiwiLean.P5e.ConeWhiten
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! A pointed cone in a nontrivial Euclidean space cannot contain
a ball around zero. Interior directions are automatically nonzero. -/
namespace KiwiLean.P5e.KOrder
open KiwiLean.P5e.Squash Metric

theorem ne_zero_of_interior {d : ℕ} {K : Set (Euclid d)} {v : Euclid d}
    (hd : 2 ≤ d) (hk : Pointed K) (hv : v ∈ interior K) : v ≠ 0 := by
  rintro rfl
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv)
  obtain ⟨x,hx⟩ := exists_norm_eq (Euclid d) (half_pos hr).le
  have h₁ : x ∈ K := hB (by rw [mem_ball,dist_zero_right,hx]; exact half_lt_self hr)
  have h₂ : -x ∈ K := hB (by rw [mem_ball,dist_zero_right,norm_neg,hx]; exact half_lt_self hr)
  rw [hk.pointed x h₁ h₂,norm_zero] at hx
  exact (half_pos hr).ne hx

#print axioms ne_zero_of_interior
end KiwiLean.P5e.KOrder