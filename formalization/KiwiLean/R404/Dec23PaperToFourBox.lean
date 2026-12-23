import KiwiLean.R404.Dec23NolinCharacteristicWindow
import KiwiLean.R404.Dec23FourBoxWindowExtension
/-! Genuine physical domain transfer: the calibrated small Nolin/DGLZ aperture
on the origin-only four-arm event controls every fixed compact aperture, at
all translates and all subradii of 2R. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Real Set MeasureTheory Filter KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem four_box_windows_from_physical_two_paper_inputs
    {D:ℝ→Set Site} {B C₄ C₆ β:ℝ}
    (disks:PhysicalArm.DiskMasks D B) (powers:Nolin.DiskPowers D B C₄ C₆ β)
    {L:Icc (0:ℝ) 1→ℕ} {u₀ a G:ℝ} (raw:Nolin.NearLength L u₀ a G)
    {Λ:ℝ} (Λ0:0≤Λ) : ∃ K:ℝ,1≤K ∧ UniformFourBoxWindow Λ K := by
  obtain ⟨e,ep,⟨U,U1,four⟩,_six⟩:=Nolin.windows_from_two_papers disks powers raw
  have H:Clock.Window e U:=four
  exact H.uniform ep U1 Λ Λ0

#print axioms four_box_windows_from_physical_two_paper_inputs
end KiwiLean.R404.Triangular
end
