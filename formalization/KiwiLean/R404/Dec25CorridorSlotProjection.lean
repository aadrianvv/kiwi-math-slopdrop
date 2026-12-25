import KiwiLean.R404.Dec25CorridorSeamCoupling

/-! Child queries on a moving mesh do not acquire an ad hoc continuum
distribution. A query either disappears outright, or is exactly one
ordinary crossing in one specified child, with two *unmasked* banks.
The admissibility bit is deterministic and may be calibrated separately. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set MeasureTheory Filter
open KiwiLean.R404.GPSRoom
open scoped Classical Topology
variable {I:Type*}

def usedSlot (active:I→Prop)(side:I→Bool):Slot I→Prop
  | .inl _ => True
  | .inr (.inl i) => active i
  | .inr (.inr (.inl j)) => active j
  | .inr (.inr (.inr (i,j))) => side j= !(side i) ∧ active i ∧ active j

def childSide (side:I→Bool):Slot I→Bool
  | .inl s => s
  | .inr (.inl i) => side i
  | .inr (.inr (.inl j)) => !(side j)
  | .inr (.inr (.inr (_,j))) => side j

def childLeft (P:Set Site)(V:I→Set Site):Slot I→Set Site
  | .inl _ => P
  | .inr (.inl _) => P
  | .inr (.inr (.inl i)) => V i
  | .inr (.inr (.inr (i,_))) => V i

def childRight (Q:Set Site)(V:I→Set Site):Slot I→Set Site
  | .inl _ => Q
  | .inr (.inl i) => V i
  | .inr (.inr (.inl _)) => Q
  | .inr (.inr (.inr (_,j))) => V j

private theorem left_empty (D P:Set Site):¬across D ∅ P:=by
  rintro ⟨_,h,_⟩;exact h
private theorem right_empty (D P:Set Site):¬across D P ∅:=by
  rintro ⟨_,_,_,h,_⟩;exact h

theorem child_slot_exact (active:I→Prop)(side:I→Bool)(W:Bool→Set Site)
    (P Q:Set Site)(V:I→Set Site)(j:Slot I):
    oppositeReads side (bits W P Q (maskedPatch active V) side) j=true ↔
      usedSlot active side j ∧ across (W (childSide side j)) (childLeft P V j) (childRight Q V j):=by
  rcases j with b|i|i|⟨i,j⟩
  · simp [oppositeReads,bits,usedSlot,childSide,childLeft,childRight]
  · by_cases hi:active i <;>
      simp [oppositeReads,initial,bits,maskedPatch,hi,usedSlot,childSide,childLeft,childRight,right_empty]
  · by_cases hi:active i <;>
      simp [oppositeReads,terminal,bits,maskedPatch,hi,usedSlot,childSide,childLeft,childRight,left_empty]
  by_cases hi:active i <;> by_cases hj:active j <;>
    simp [oppositeReads,linkSlot,bits,maskedPatch,hi,hj,usedSlot,childSide,childLeft,childRight,left_empty,right_empty]

theorem eventCauchy_congr {Ω:Type*}[MeasurableSpace Ω]{μ:Measure Ω}
    {A B:ℕ→Set Ω}(eq:∀ᶠ n in atTop,A n=B n)(ca:eventCauchy μ B):eventCauchy μ A:=by
  have l:Tendsto (Prod.fst:ℕ×ℕ→ℕ) atTop atTop:=
    tendsto_atTop.2 fun k=>eventually_atTop.2 ⟨(k,k),fun _ h=>h.1⟩
  have r:Tendsto (Prod.snd:ℕ×ℕ→ℕ) atTop atTop:=
    tendsto_atTop.2 fun k=>eventually_atTop.2 ⟨(k,k),fun _ h=>h.2⟩
  intro ε pos
  filter_upwards [l.eventually eq,r.eventually eq,ca ε pos] with p a b pay
  simpa only [a,b] using pay

theorem eventCauchy_empty {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω):eventCauchy μ (fun _=>∅):=by
  intro ε pos
  exact Eventually.of_forall (fun _=>by simpa only [errors,sdiff_self,union_self,measureReal_empty] using pos.le)

theorem cauchy_used_children {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)
    (g:ℕ→Ω→Bool→Set Site)(P Q:ℕ→Set Site)(V:ℕ→I→Set Site)(side:I→Bool)
    (active:ℕ→I→Prop)(A:I→Prop)(st:∀ᶠ n in atTop,∀i,active n i ↔ A i)
    (good:∀j:Slot I,usedSlot A side j→eventCauchy μ (fun n=>{x|
      across (g n x (childSide side j)) (childLeft (P n) (V n) j) (childRight (Q n) (V n) j)})):
    ∀j:Slot I,eventCauchy μ (fun n=>{x|oppositeReads side (bits (g n x) (P n) (Q n)
      (maskedPatch (active n) (V n)) side) j=true}):=by
  intro j
  have used:∀ᶠ n in atTop,usedSlot (active n) side j ↔ usedSlot A side j:=by
    filter_upwards [st] with n f
    rcases j with b|i|i|⟨i,j⟩
    · rfl
    · exact f i
    · exact f i
    · exact and_congr Iff.rfl (and_congr (f i) (f j))
  by_cases yes:usedSlot A side j
  · apply eventCauchy_congr (B:=fun n=>{x|across (g n x (childSide side j))
      (childLeft (P n) (V n) j) (childRight (Q n) (V n) j)}) _ (good j yes)
    filter_upwards [used] with n eq
    ext x; exact (child_slot_exact ..).trans (and_iff_right (eq.mpr yes))
  apply eventCauchy_congr (B:=fun _=>∅) _ (eventCauchy_empty μ)
  filter_upwards [used] with n eq
  apply eq_empty_iff_forall_notMem.mpr
  intro x hit
  exact yes (eq.mp ((child_slot_exact ..).mp hit).1)

#print axioms child_slot_exact
#print axioms cauchy_used_children
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
