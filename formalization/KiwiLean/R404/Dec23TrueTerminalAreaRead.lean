import KiwiLean.R404.Dec23ExplicitTerminalDiagram
import KiwiLean.R404.Dec23PhysicalSignedRead
/-! Quantitative read of a genuine moving Bernoulli area probe using only
ordinary common-component answers and the two old critical weight vectors.
No labels of limiting components are chosen. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal TerminalArea
open scoped ENNReal symmDiff Classical
variable {ι:Type*} [Fintype ι]

theorem signed_area_from_finite_diagram (W I seeds A:Finset Site)(iW:I⊆W)(sub:A⊆seeds)
    (idx:Site→ι)(Q:ι→Set Site)(G:Site→Prop)(keep:Finset ι→Bool)(guards:Finset (ι×ι))
    {frame:Set Site}{p:Icc (0:ℝ) 1}{v:ArmLabels}{s t:ℕ}{r k u ρ L B:ℝ}
    (k0:0≤k)(sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
    (buf:∀z∈W,cellBuffer frame z r)
    (cover:∀x∈seeds,∃a∈A,sitePiece (thresholdBoard frame p v) x=sitePiece (thresholdBoard frame p v) a)
    (large:∀x∈A,separatedHit (terminalSignature (thresholdBoard frame p v) Q) guards x→
       pieceSpans (thresholdBoard frame p v) x (2*r))
    (distinct:∀x∈A,∀y∈A,x≠y→¬Walk (thresholdBoard frame p v) x y)
    (self:∀z∈W,z∈Q (idx z))(small:∀z∈W,Q (idx z)⊆boxAround z (s-1))
    (gate:∀z∈W,(v∈siteArmFlag critical r z→G z) ∧ (G z→v∈siteArmFlag critical (r/2) z))
    (φ:ℝ→ℝ)(L0:0≤L)(B0:0≤B)(zero:∀r:ℝ,r≤ρ→φ r=0)
    (bound:∀r:ℝ,|φ r|≤B)(lip:∀r s:ℝ,|φ r-φ s|≤L*|r-s|)
    (safe:2*(k*occupationError W p r s t v)<u)(away:u+k*occupationError W p r s t v≤ρ):
    let U:=thresholdBoard frame p v
    let sig:=terminalSignature U Q
    let C:=A.filter (separatedHit sig guards)
    let m:=pieceWeight k W U
    let w:=fun x=>if keep (sig x) then pieceWeight k I U x else 0
    let e:=k*occupationError W p r s t v
    let d:=k*occupationError I p r s t v
    |(∑x∈C,w x*φ (m x))-diagramProbe φ keep (finiteTerminalDiagram U seeds W I idx Q G k guards)|≤
      (∑x∈C,w x)*(L*e)+(∑x∈C,m x)/(u-e)*(d*B):=by
  intro U sig C m w e d
  rw [finite_terminal_diagram_read U seeds W I A sub idx Q G k guards cover φ keep]
  exact physical_weighted_terminal_read W I C iW idx Q G keep k0 sp st room buf
    (fun x hx=>large x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
    (fun x hx y hy=>distinct x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
    self small gate φ L0 B0 zero bound lip safe away

#print axioms signed_area_from_finite_diagram
end KiwiLean.R404.Triangular.RecordCross
end
