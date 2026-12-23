import KiwiLean.R404.Dec23TerminalDiagramMean
import KiwiLean.R404.Dec23ActualPieceRepresentatives
/-! An explicitly unlabelled finite diagram. Each Boolean coordinate asks
whether ONE ordinary in-frame component hits all the indicated terminals
and one of finitely many separated pairs; the two real vectors contain
only critical arm-site masses in fixed cells, not signed cluster areas. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal TerminalArea
open scoped ENNReal symmDiff Classical
variable {ι:Type*} [Fintype ι]

def finiteTerminalDiagram (U:Set Site)(seeds W I:Finset Site)(idx:Site→ι)(Q:ι→Set Site)
    (G:Site→Prop)(k:ℝ)(guards:Finset (ι×ι)):TerminalDiagram ι:=
  ⟨fun S=>decide (∃q∈guards,Hits seeds (terminalSignature U Q) (insert q.1 (insert q.2 S))),
    fun j=>k*criticalCellWeight W idx G j,fun j=>k*criticalCellWeight I idx G j⟩

theorem finite_terminal_diagram_read (U:Set Site)(seeds W I A:Finset Site)(sub:A⊆seeds)
    (idx:Site→ι)(Q:ι→Set Site)(G:Site→Prop)(k:ℝ)(guards:Finset (ι×ι))
    (cover:∀x∈seeds,∃a∈A,sitePiece U x=sitePiece U a)(φ:ℝ→ℝ)(keep:Finset ι→Bool):
    let sig:=terminalSignature U Q
    diagramProbe φ keep (finiteTerminalDiagram U seeds W I idx Q G k guards)=
    ∑S∈maximalFamily (A.filter (separatedHit sig guards)) sig,
      (if keep S then k*cellSignatureMass I idx G S else 0)*φ (k*cellSignatureMass W idx G S):=by
  intro sig
  let d:=finiteTerminalDiagram U seeds W I idx Q G k guards
  let A':=A.filter (separatedHit sig guards)
  have reduce (S:Finset ι):Hits seeds sig S ↔ Hits A sig S:=by
    constructor
    · rintro ⟨x,hx,hit⟩
      obtain ⟨a,aa,own⟩:=cover x hx
      have eq:sig x=sig a:=by
        ext j;change j∈terminalSignature U Q x ↔ j∈terminalSignature U Q a
        simp only [mem_terminalSignature,own]
      exact ⟨a,aa,eq ▸ hit⟩
    · rintro ⟨a,aa,H⟩;exact ⟨a,sub aa,H⟩
  have predicate:(fun S=>d.1 S=true)=Hits A' sig:=by
    funext S;apply propext
    change (decide (∃q∈guards,Hits seeds sig (insert q.1 (insert q.2 S)))=true) ↔ _
    rw [decide_eq_true_eq]
    simp_rw [reduce]
    exact (hits_separated_iff A sig guards S).symm
  change measuredProbe (fun S=>d.1 S=true) d.2.1 d.2.2 φ keep=_
  rw [predicate]
  unfold measuredProbe
  rw [show maximalObserved (Hits A' sig)=maximalFamily A' sig from by
    ext S;simp [maximalObserved,maximalFamily,MaxHits]]
  apply Finset.sum_congr rfl
  intro S _
  change (if keep S then (∑j∈S,k*criticalCellWeight I idx G j)*φ (∑j∈S,k*criticalCellWeight W idx G j) else 0)=_
  by_cases mem:keep S=true
  · simp only [mem,ite_true,cellSignatureMass,Finset.mul_sum]
  · simp only [mem,ite_false,zero_mul]

#print axioms finite_terminal_diagram_read
end KiwiLean.R404.Triangular.RecordCross
end
