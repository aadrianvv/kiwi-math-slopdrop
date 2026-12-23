import KiwiLean.R404.Dec23FixedCellArmGate
/-! Unlabelled common-component reads through finitely many deterministic
terminals. Pairwise existential crossings need not use the same component:
one qualifying component must visit **all** of the indicated cells.
No matched list of whole nearcritical supports, and no new area law,
enters this deterministic signed bridge. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Real MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical

def sameLargePiece {ι:Type*} (U:Set Site)(P:Site→Prop)(z:ι→Site):Prop:=
  ∃x:Site,P x ∧ ∀i,z i∈sitePiece U x

def onePieceThroughCells {ι:Type*} (U:Set Site)(P:Site→Prop)(Q:ι→Set Site):Prop:=
  ∃x:Site,P x ∧ ∀i,∃y∈sitePiece U x,y∈Q i

/-- Under the actual two-sign microscopic filter, arbitrary terminal
networks only need the one Boolean "one component through every cell",
not an enumeration/matching of every macroscopic component. The
qualifying predicate may also impose that it misses the exterior rim. -/
theorem signed_common_terminals {ι:Type*}{frame:Set Site}{p:Icc (0:ℝ) 1}{v:ArmLabels}
    {s t:ℕ}{r:ℝ}(sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
    (P:Site→Prop)(large:∀x,P x→pieceSpans (thresholdBoard frame p v) x (2*r))
    (z:ι→Site)(Q:ι→Set Site)(self:∀i,z i∈Q i)(inside:∀i,Q i⊆boxAround (z i) (s-1))
    (buf:∀i,cellBuffer frame (z i) r)
    (G:ι→Prop)(gate:∀i,(v∈siteArmFlag critical r (z i)→G i) ∧ (G i→v∈siteArmFlag critical (r/2) (z i))):
    (sameLargePiece (thresholdBoard frame p v) P z ∧ ¬((∀i,G i) ∧ onePieceThroughCells (thresholdBoard frame p v) P Q) →
      ∃i,v∈flippedArmFlag p critical r (z i)) ∧
    (((∀i,G i) ∧ onePieceThroughCells (thresholdBoard frame p v) P Q) ∧ ¬sameLargePiece (thresholdBoard frame p v) P z →
      ∃i,v∈flippedArmFlag p critical (r/2) (z i) ∨ shortcutThresholdConfig p v∈fullPlaneArm (z i) (s-1)∩twinOpenAnnulus (z i) s t):=by
  constructor
  · rintro ⟨⟨x,hx,all⟩,miss⟩
    have common:onePieceThroughCells (thresholdBoard frame p v) P Q:=⟨x,hx,fun i=>⟨z i,all i,self i⟩⟩
    have M:¬∀i,G i:=fun h=>miss ⟨h,common⟩
    obtain ⟨i,no⟩:=not_forall.mp M
    exact ⟨i,(two_sign_gate_assignment sp st room (buf i) (large x hx) (gate i)).1 ⟨all i,fun H=>no H.1⟩⟩
  · rintro ⟨⟨flags,x,hx,all⟩,miss⟩
    have M:¬∀i,z i∈sitePiece (thresholdBoard frame p v) x:=fun h=>miss ⟨x,hx,h⟩
    obtain ⟨i,notin⟩:=not_forall.mp M
    obtain ⟨y,mem,hit⟩:=all i
    exact ⟨i,(two_sign_gate_assignment sp st room (buf i) (large x hx) (gate i)).2
           ⟨⟨flags i,y,mem,inside i hit⟩,notin⟩⟩

#print axioms signed_common_terminals
end KiwiLean.R404.Triangular.RecordCross
end
