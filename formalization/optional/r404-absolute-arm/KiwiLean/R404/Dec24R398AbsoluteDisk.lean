import KiwiLean.R398.OneArmViaCardy
import KiwiLean.R398.KSMarkedCardy

/-!
The critical Euclidean one-arm law needed on both sides of the
cluster-size/shape theorem has no external probability assumption.
Rank 16 supplies its positive prefactor and power saving on exactly
the origin-to-disk product event. Load the repository's existing
optional R398 conformal-map provider; no donor sources are vendored.
-/
namespace KiwiLean.R404.Triangular
open KiwiLean.R398
open KiwiLean.R398.Arm.Transform.Stop.Peel

theorem proved_disk_one_arm :
    ∃ d η : ℝ, 0 < d ∧ 0 < η ∧ Arm.DiskPrefactor d η := by
  obtain ⟨η,d,c,hη,hd,_,_,disk,_,_⟩ := oneArm_diameter_of_Cardy markedCardy
  exact ⟨d,min η 1,hd,lt_min hη zero_lt_one,disk⟩

#print axioms proved_disk_one_arm
end KiwiLean.R404.Triangular
