import KiwiLean.R404.Dec23LeadingFromPhysicalFourWindow
import KiwiLean.R404.Dec23FourSixPhysicalOrders

/-! Leading ranked R404 formula from the qualified physical four/six-arm
papers, one-arm disk limit, raw exterior crossing decay, and the ordinary
finite-domain law of an *unrooted* macroscopic area test. No value or
existence of c_V, macroscopic rooted intensity, resultant F, higher-derivative
Fourier profile, or smoothness of a continuum mass distribution is assumed.
The remaining unmarked ensemble and published percolation estimates are
explicit mathematical premises, not new Lean axioms. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Topology

theorem leading_ranked_from_ordinary_ensembles
    {D:ℝ→Set Site} {B:ℝ} (disks:PhysicalArm.DiskMasks D B)
    (raw:Nolin.PaperArmUpper D) {ε β:ℝ} (eps:ε<1/2) (four:∀w:Nolin.MixedWord 4,Nolin.QualifiedWord ε w)
    (six:∀w:Nolin.MixedWord 6,Nolin.QualifiedWord ε w) (b0:0<β) (b1:β<11/12)
    {c:ℝ} (hc:0<c) (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (crossing:OffCriticalCrossingDecay) (ordinary:∀x:ℝ,∀h:ℕ,0<h→Nonempty (OrdinaryApertureBand x h)):
    LeadingRankedConclusion:=by
  obtain ⟨b,bp,⟨U,U1,win⟩,_six⟩:=Nolin.physical_windows_from_disk_limit disks raw eps four six b0 b1 hc disk
  exact leading_ranked_of_physical_four_window bp U1 win hc disk crossing ordinary

#print axioms leading_ranked_from_ordinary_ensembles
end KiwiLean.R404.Triangular.RecordCross
end
