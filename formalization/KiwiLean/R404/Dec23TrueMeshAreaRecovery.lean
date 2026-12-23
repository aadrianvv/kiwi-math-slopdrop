import KiwiLean.R404.Dec23TerminalCellArea
import KiwiLean.R404.Dec23NestedSignatureCharge
import KiwiLean.R404.Dec23MaximalTerminalReads
/-! Genuine deterministic reconstruction on the common percolation labels.
The right side only asks singleton/multiple-terminal unweighted connectivity
and the ordinary critical cell measures. Distinct signed clusters are never
assumed to have incomparable or uniquely labelled footprints. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal TerminalArea
open scoped ENNReal symmDiff Classical
variable {ι:Type*} [Fintype ι]

theorem signed_true_mesh_recovery (W A:Finset Site)(idx:Site→ι)(Q:ι→Set Site)(G:Site→Prop)
    {frame:Set Site}{p:Icc (0:ℝ) 1}{v:ArmLabels}{s t:ℕ}{r w u:ℝ}
    (wp:0≤w)(sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
    (buf:∀z∈W,cellBuffer frame z r)(large:∀x∈A,pieceSpans (thresholdBoard frame p v) x (2*r))
    (distinct:∀x∈A,∀y∈A,x≠y→¬Walk (thresholdBoard frame p v) x y)
    (self:∀z∈W,z∈Q (idx z))(small:∀z∈W,Q (idx z)⊆boxAround z (s-1))
    (gate:∀z∈W,(v∈siteArmFlag critical r z→G z) ∧ (G z→v∈siteArmFlag critical (r/2) z))
    (low:2*(w*(flippedSiteCount W p critical r v+flippedSiteCount W p critical (r/2) v+crowdedSiteCount W p s t v))<u)
    (f:Finset ι→ℝ):
    let sig:=terminalSignature (thresholdBoard frame p v) Q
    let ψ:=fun S=>w*cellSignatureMass W idx G S
    ∑x∈A.filter (fun x=>u≤ψ (sig x)),f (sig x)=∑S∈readSignatures A sig ψ u,f S:=by
  let U:=thresholdBoard frame p v
  let E:=flippedSiteCount W p critical r v+flippedSiteCount W p critical (r/2) v+crowdedSiteCount W p s t v
  let sig:=terminalSignature U Q
  let ψ:=fun S=>w*cellSignatureMass W idx G S
  let m:=fun x=>w*((W.filter (fun z=>z∈sitePiece U x)).card:ℝ)
  change ∑x∈A.filter (fun x=>u≤ψ (sig x)),f (sig x)=∑S∈readSignatures A sig ψ u,f S
  apply sum_from_terminal_reads A sig m ψ low _ _ f
  · intro x hx
    change |w*_-w*_|≤w*E
    rw [←mul_sub,abs_mul,abs_of_nonneg wp]
    exact mul_le_mul_of_nonneg_left (signed_mesh_component_count W idx Q G sp st room buf (large x hx) self small gate) wp
  · intro x hx y hy ney nest
    apply mul_le_mul_of_nonneg_left _ wp
    refine nested_cells_charge_mass W sp st room buf (large x hx) (large y hy) (distinct x hx y hy ney) G gate ?_
    intro z wz mem
    have here:idx z∈sig x:=mem_terminalSignature.mpr ⟨z,mem,self z wz⟩
    obtain ⟨a,Aa,qa⟩:=mem_terminalSignature.mp (nest here)
    exact ⟨a,Aa,small z wz qa⟩

#print axioms signed_true_mesh_recovery
end KiwiLean.R404.Triangular.RecordCross
end
