import KiwiLean.R404.Dec23SquareAmplitudeFromGPS
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalTest
open Set KiwiLean.R398.Arm
theorem faceSite_near {R:ℝ} (big:2≤R) {z:Site} (hz:z∈faceSites R):euclideanRadius z<R/2 := by
  simpa only [faceSites,ite_eq_left big,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using hz
theorem faceSite_box {R:ℝ} (big:2≤R) {z:Site} (hz:z∈faceSites R): latticeDist 0 z ≤ ⌊R⌋₊ := by
  have h:=faceSite_near big hz
  have h' : (siteRadius z:ℝ)≤R := by linarith only [h,latticeRadius_le_twice_euclidean z]
  simpa only [latticeDist,sub_zero] using ((Nat.le_floor_iff (by linarith only [big]:0≤R)).mpr h')
theorem far_of_rim {R:ℝ} {z x:Site} (h:x∈circleRim z R) : R-euclideanRadius z-1 ≤ euclideanRadius x := by
  obtain ⟨u,hu,dist⟩:=h
  exact (disk_bounds z R).2 ⟨u,hu,dist.ge⟩
#print axioms faceSite_box
#print axioms far_of_rim
end KiwiLean.R404.Triangular.PivotalTest
