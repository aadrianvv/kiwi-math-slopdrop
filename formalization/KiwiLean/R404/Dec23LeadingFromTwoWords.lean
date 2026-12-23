import KiwiLean.R404.Dec23LeadingFromPhysicalFourWindow
import KiwiLean.R404.Dec23TwoWordFourWindow

/-! Sharpened leading-only rank reduction: of Nolin's comparisons, only
the two checker/paired four-arm necklaces at subcritical parameters and
above their own start thresholds are needed; the DGLZ estimate is only
the critical fixed-start four-arm upper. No six-arm event, Kesten
product, volume-tail amplitude or rooted intensity is an assumption. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem leading_ranked_of_two_subcritical_words {D:ℝ→Set Site} {B:ℝ}
    (disks:PhysicalArm.DiskMasks D B) (raw:Nolin.FixedFourOrder D) {ε:ℝ} (eps:ε<1/2)
    (checker:Nolin.SubcriticalWord ε Nolin.checker) (paired:Nolin.SubcriticalWord ε Nolin.paired)
    {c:ℝ} (hc:0<c) (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (crossing:OffCriticalCrossingDecay) (ordinary:∀x:ℝ,∀h:ℕ,0<h→Nonempty (OrdinaryApertureBand x h)):
    LeadingRankedConclusion:=by
  have one:∀ᶠ u:ℝ in atTop,c/2≤u^armExponent*diskProb u ∧ u^armExponent*diskProb u≤c+1:=
    ((disk.eventually (eventually_gt_nhds (half_lt_self hc))).and (disk.eventually (eventually_lt_nhds (lt_add_one c)))).mono
      (fun _ z=>⟨z.1.le,z.2.le⟩)
  obtain ⟨b,bp,⟨U,U1,win⟩,_⟩:=Nolin.four_window_from_two_subcritical_words disks raw eps checker paired (half_pos hc) one
  exact leading_ranked_of_physical_four_window bp U1 win hc disk crossing ordinary

#print axioms leading_ranked_of_two_subcritical_words
end KiwiLean.R404.Triangular.RecordCross
end
