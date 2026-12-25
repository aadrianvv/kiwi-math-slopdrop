import KiwiLean.R404.RingDiskScale
/-! # A clipped disk works uniformly even at relative radius two -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Filter KiwiLean.R404.Triangular KiwiLean.R398.Arm

def replicaRadius (M a : ℝ) := min (a*M+2) (2*M-2)

theorem uniform_disk_scale {M a : ℝ} (big : 4 ≤ M) (one : 1 ≤ a) (two : a ≤ 2) :
    let V := disk (replicaRadius M a); Domain V ∧ M ≤ radius V ∧ radius V < 2*M ∧
      |radius V-a*M| ≤ 3 := by
  have mp : 0 ≤ M := by linarith
  have low := le_mul_of_one_le_left mp one
  have high := mul_le_mul_of_nonneg_right two mp
  have ml : M+2 ≤ replicaRadius M a := le_min (by linarith only [low]) (by linarith only [big])
  have mh : replicaRadius M a ≤ 2*M-2 := min_le_right ..
  have al : a*M-2 ≤ replicaRadius M a := le_min (by linarith) (by linarith only [high])
  have ah : replicaRadius M a ≤ a*M+2 := min_le_left ..
  obtain ⟨l,h⟩ := radius_disk (show 1 < replicaRadius M a by linarith only [big,ml])
  dsimp only
  refine ⟨disk_domain (by linarith),by linarith only [l,ml],by linarith only [mh,h],?_⟩
  rw [abs_le]
  constructor <;> linarith only [l,h,al,ah]

#print axioms uniform_disk_scale
end KiwiLean.R404.RingTransfer
