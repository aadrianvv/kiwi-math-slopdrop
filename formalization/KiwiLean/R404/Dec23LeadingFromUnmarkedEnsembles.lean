import KiwiLean.R404.Dec23OrdinaryNearCriticalBands
import KiwiLean.R404.Dec23LeadingRankedReduction
import KiwiLean.R404.Dec23LeadingExterior
import KiwiLean.R404.Dec23FourSixPhysicalOrders
import KiwiLean.R404.Dec23RectFromUniformFour
import KiwiLean.R404.Dec23FullApertureFourier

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
  have env:∃M D:ℝ,CriticalEnvelope M D:=critical_envelope_from_two_sided_order (a₀:=c/2) (B:=c+1) (half_pos hc)
    ((disk.eventually (eventually_gt_nhds (half_lt_self hc))).and (disk.eventually (eventually_lt_nhds (lt_add_one c)))|>.mono
       fun _ h=>⟨h.1.le,h.2.le⟩)
  have geom (Λ:ℝ) (Λ0:0≤Λ):∃a q k V:ℝ,JointFisherGeometry Λ 1 a q k V:=by
    obtain ⟨K,K1,W⟩:=win.uniform bp U1 Λ Λ0
    exact joint_geometry_from_disk_limit_and_four hc disk env Λ0 K1 zero_lt_one W
  have upper (Λ:ℝ) (Λ0:0≤Λ):UniformLocalUpper Λ 1 1:=by
    obtain ⟨a,q,k,V,G⟩:=geom Λ Λ0
    exact uniform_local_upper_of_actual_geometry Λ0 G 1 zero_lt_one
  obtain ⟨K,K1,W⟩:=win.uniform bp U1 1 zero_le_one
  have rect:=reference_rectangles_from_limit_and_crossings hc disk env K1 W crossing
  have escape:=finite_escape_of_reference_rectangles hc disk rect
  apply leading_ranked_of_physical_bands upper _ (positive_records_from_limit_and_four hc disk env K1 W)
    (leading_exterior_of_rectangle_and_first rect (upper _ zero_le_one))
  intro x h hp
  obtain ⟨a,q,k,V,G⟩:=geom (|x|+1) (by positivity)
  exact mesoscopic_intensity_from_ordinary_area (ordinary x h hp).some (compact_arm_of_joint G) escape

#print axioms leading_ranked_from_ordinary_ensembles
end KiwiLean.R404.Triangular.RecordCross
end
