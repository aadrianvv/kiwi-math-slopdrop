import KiwiLean.R404.Dec23NolinPhysicalSquareBootstrap
import KiwiLean.R404.Dec23FullApertureGoodRecords
import KiwiLean.R404.Dec23FullApertureFourier

/-! Compact-aperture inputs used by the leading R404 near-critical profile.
The only stochastic priors are the sharpened critical disk one-arm,
critical polychromatic powers, and Nolin's literal below-length word
comparison. There is no independent lower bound on the characteristic
product, no assumed local mass, and no assumed Fisher or reservoir budget. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem leading_inputs_below_length_only {D:ℝ→Set Site} {B C₄ C₆ β:ℝ}
    (disks:PhysicalArm.DiskMasks D B) (powers:Nolin.DiskPowers D B C₄ C₆ β)
    {ε G:ℝ} (eps:ε<1/2) (words:Nolin.BelowLengthWords ε G)
    {c η:ℝ} (hc:0<c) (he:0<η) (one:DiskPrefactor c η) {Λ:ℝ} (non:0≤Λ):
    UniformGoodRecords Λ ∧ ∀ u:ℝ,0<u→UniformLocalUpper Λ 0 u ∧ UniformLocalUpper Λ 1 u:=by
  obtain ⟨e,ep,⟨U,U1,origin⟩,_six⟩:=Nolin.windows_from_below_length_only disks powers eps words hc he one
  obtain ⟨K,K1,W⟩:=origin.uniform ep U1 Λ non
  obtain ⟨a,q,b,V,H⟩:=joint_geometry_from_uniform_four_boxes hc he one non K1 (by norm_num:(0:ℝ)<3) W
  obtain ⟨a',q',b',V',H'⟩:=joint_geometry_from_uniform_four_boxes hc he one non K1 zero_lt_one W
  exact ⟨good_records_of_full_joint_geometry H,fun u pos=> ⟨uniform_local_upper_of_actual_geometry non H' 0 pos,uniform_local_upper_of_actual_geometry non H' 1 pos⟩⟩

#print axioms leading_inputs_below_length_only
end KiwiLean.R404.Triangular.RecordCross
end
