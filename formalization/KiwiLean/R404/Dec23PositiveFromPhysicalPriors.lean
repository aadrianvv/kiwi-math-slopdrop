import KiwiLean.R404.Dec23NolinCharacteristicWindow
import KiwiLean.R404.Dec23FourBoxWindowExtension
import KiwiLean.R404.Dec23RectFromUniformFour

/-! No direct comparison on an arbitrary disk discretization, no global
four-arm power on the unit aperture, and no positive atom, marginal product,
local CLT or mass asymptotic is presumed. The only imported analytic inputs
are the separately stated physical disk-power and characteristic-length laws
and the critical Euclidean one-arm prefactor. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Real Set MeasureTheory Filter KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem positive_records_from_physical_two_paper_inputs {c η:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    {D:ℝ→Set Site} {B C₄ C₆ β:ℝ}
    (disks:PhysicalArm.DiskMasks D B) (powers:Nolin.DiskPowers D B C₄ C₆ β)
    {L:Icc (0:ℝ) 1→ℕ} {u₀ a G:ℝ} (raw:Nolin.NearLength L u₀ a G) : PositiveRecordInputs := by
  obtain ⟨e,ep,⟨U,U1,four⟩,_six⟩:=Nolin.windows_from_two_papers disks powers raw
  have H:Clock.Window e U:=four
  obtain ⟨K,K1,W⟩:=H.uniform ep U1 1 (by norm_num)
  exact positive_records_from_uniform_four_boxes hc hη disk K1 W

#print axioms positive_records_from_physical_two_paper_inputs
end KiwiLean.R404.Triangular
end
