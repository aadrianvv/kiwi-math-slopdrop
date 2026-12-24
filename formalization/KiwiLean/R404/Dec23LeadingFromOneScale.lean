import KiwiLean.R404.Dec23LeadingFromTwoWords
import KiwiLean.R404.Dec23NolinOneScalePhysical

/-! The exterior hypothesis here is a single genuinely measured easy-crossing
scale at each subcritical probability close to the threshold. Independently
concatenating slabs proves all larger-scale exponential tails. No raw
assumption asks for an already exponentiated crossing bound. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem leading_ranked_of_one_exterior_scale {D:ℝ→Set Site} {B:ℝ}
    (disks:PhysicalArm.DiskMasks D B) (raw:Nolin.FixedFourOrder D) {ε:ℝ} (eps:ε<1/2)
    (checker:Nolin.SubcriticalWord ε Nolin.checker) (paired:Nolin.SubcriticalWord ε Nolin.paired)
    {c:ℝ} (hc:0<c) (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (seed:Nolin.NearEasySeed) (ordinary:∀x:ℝ,∀h:ℕ,0<h→Nonempty (OrdinaryApertureBand x h)):
    LeadingRankedConclusion:=
  leading_ranked_of_two_subcritical_words disks raw eps checker paired hc disk
    (Nolin.outside_decay_from_one_measured_scale seed) ordinary

#print axioms leading_ranked_of_one_exterior_scale
end KiwiLean.R404.Triangular.RecordCross
end
