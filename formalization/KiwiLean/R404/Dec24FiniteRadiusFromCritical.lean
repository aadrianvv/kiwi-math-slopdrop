import KiwiLean.R404.Dec24FiniteRadiusPowerCore
import KiwiLean.R404.Dec24CriticalBoxArms

/-! No additional critical finite-radius theorem is required beyond the
rank-16 sharp disk one-arm limit and the literal reference rectangles. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory OrdinaryArms
open scoped Topology

theorem finiteRadiusPowerInputs_of_disk_limit
    (H : ReferenceRectangleInputs) {d : ℝ} (hd : 0<d)
    (sharp : Tendsto (fun r : ℝ => r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d)) :
    ∃ A B c : ℝ, 0≤A ∧ 0≤B ∧ 0<c ∧
      ∀ p : Set.Icc (0:ℝ) 1, FiniteRadiusPowerInputs p A B c := by
  obtain ⟨k,K,hk,hK,arm⟩ := critical_box_powers hd sharp
  apply finiteRadiusPowerInputs_of_rectangles H hK.le
  intro p hp L hL
  have E : p=KiwiLean.R398.Arm.critical := Subtype.ext hp
  rw [E]
  exact (arm L hL).2

#print axioms finiteRadiusPowerInputs_of_disk_limit
end KiwiLean.R404.Triangular
end
