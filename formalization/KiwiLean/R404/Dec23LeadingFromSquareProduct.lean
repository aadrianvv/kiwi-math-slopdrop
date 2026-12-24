import KiwiLean.R404.Dec23KestenExterior
import KiwiLean.R404.Dec23LeadingFromOneScale
/-! Published four-arm upper and single-hex four-arm lower serve different
purposes. The lower, the Kesten upper product and high-probability RSW remove
all standalone hypotheses on rare negative-time/exterior rectangles.
The ordinary nonzero-tilt unmarked area law remains a separate input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem leading_ranked_of_square_length_product {D:ℝ→Set Site} {B:ℝ}
    (disks:PhysicalArm.DiskMasks D B) (upper:Nolin.FixedFourOrder D) {ε:ℝ} (eps:ε<1/2)
    (checker:Nolin.SubcriticalWord ε Nolin.checker) (paired:Nolin.SubcriticalWord ε Nolin.paired)
    {c:ℝ} (hc:0<c) (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (lower:Nolin.CriticalSingleHexLower) (rsw:Nolin.HighMajorityRSW2)
    (product:∀v:ℝ,0<v→v<1/2→Nolin.UpperAtFirstFailure v)
    (ordinary:∀x:ℝ,∀h:ℕ,0<h→Nonempty (OrdinaryApertureBand x h)):LeadingRankedConclusion:=
  leading_ranked_of_one_exterior_scale disks upper eps checker paired hc disk
    (Nolin.near_easy_from_square_failure lower rsw product) ordinary

#print axioms leading_ranked_of_square_length_product
end KiwiLean.R404.Triangular.RecordCross
end
