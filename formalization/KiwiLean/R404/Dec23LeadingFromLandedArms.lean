import KiwiLean.R404.Dec23FirstFailureUpper
import KiwiLean.R404.Dec23LeadingFromOneScale
/-! Full leading statement, without any externally postulated scale product,
off-critical crossing decay, square threshold, or far-time phase seed.
The genuine lower and upper arm comparisons and the ordinary area law
remain explicit. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology
theorem leading_ranked_of_landed_arms {D:ℝ→Set Site} {B:ℝ}
    (disks:PhysicalArm.DiskMasks D B) (upper:Nolin.FixedFourOrder D) {ε:ℝ} (eps:ε<1/2)
    (checker:Nolin.SubcriticalWord ε Nolin.checker) (paired:Nolin.SubcriticalWord ε Nolin.paired)
    {c:ℝ} (hc:0<c) (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (lower:Nolin.CriticalSingleHexLower) (rsw:Nolin.HighMajorityRSW2)
    (land:∀e:ℝ,0<e→e<1/2→Nolin.LandedLowerComparison e)
    (ordinary:∀x:ℝ,∀h:ℕ,0<h→Nonempty (OrdinaryApertureBand x h)):LeadingRankedConclusion:=
  leading_ranked_of_one_exterior_scale disks upper eps checker paired hc disk
    (Nolin.near_easy_from_landed_sides lower rsw land) ordinary

#print axioms leading_ranked_of_landed_arms
end KiwiLean.R404.Triangular.RecordCross
end
