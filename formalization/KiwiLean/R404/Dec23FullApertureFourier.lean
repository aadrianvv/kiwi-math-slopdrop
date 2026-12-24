import KiwiLean.R404.Dec23GeometryFourierUpper
import KiwiLean.R404.Dec23PaperToFourBox
import KiwiLean.R404.Dec23UniformFisherWindow
noncomputable section
namespace KiwiLean.R404.Triangular
open RectangleCrossing
open Real Set Filter MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem uniform_local_upper_from_physical_two_paper_inputs {c η Λ:ℝ} (hc:0<c) (hη:0<η)
    (disk:DiskPrefactor c η) (Λ0:0≤Λ) {D:ℝ→Set Site} {B C₄ C₆ β:ℝ}
    (disks:PhysicalArm.DiskMasks D B) (powers:Nolin.DiskPowers D B C₄ C₆ β)
    {L:Icc (0:ℝ) 1→ℕ} {u₀ a G:ℝ} (raw:Nolin.NearLength L u₀ a G)
    (j:ℕ) {u:ℝ} (hu:0<u):UniformLocalUpper Λ j u:=by
  obtain ⟨K,K1,W⟩:=four_box_windows_from_physical_two_paper_inputs disks powers raw Λ0
  obtain ⟨a,q,b,U,H⟩:=joint_geometry_from_uniform_four_boxes hc hη disk Λ0 K1 zero_lt_one W
  exact uniform_local_upper_of_actual_geometry Λ0 H j hu

#print axioms uniform_local_upper_of_actual_geometry
#print axioms uniform_local_upper_from_physical_two_paper_inputs
end KiwiLean.R404.Triangular
end
