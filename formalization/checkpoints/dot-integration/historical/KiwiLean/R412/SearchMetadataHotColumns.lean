import KiwiLean.R412.SearchMetadataClockAddresses
import KiwiLean.R412.SearchMetadataSnapshotBudget
/-! Bind arbitrary ordinal and dependent strip queries to an already
materialized image. Neither the run-time cutoff nor the full LP alphabet
is regenerated at a repeated clock callback. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "IMG" => (a.currentImage p scr).1
abbrev colWitness:=snapshot_columns a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
variable (s:Snapshot a.z.2.key a.w.Label a.w.Column p scr a.n)
    (L:s.col=a.w.metadataAlphabet a.z.2.key.standardPrint List.mem_finRange)
    (N:s.degreeMax=Shape.PreparedRow.levelCount (b:=a.z.2.key) (X:=Fin a.n))
abbrev baseFrom:=a.w.runBase a.z.2.key.standardPrint List.mem_finRange s.col L s.degreeMax N s.width
abbrev extraFrom:=a.w.runExtra a.z.2.key.standardPrint List.mem_finRange s.col L s.degreeMax N s.width
abbrev stripFrom:=a.w.storedStrip a.z.2.key.standardPrint List.mem_finRange s.col L s.width
def columnAllowance (a:PriceCase h k):=2*(3*a.d+6)+(1+a.col.seq.1.length*(a.d+4)+3)+5
theorem growColumnAllowance : Grow (fun a:PriceCase h k=>a.columnAllowance) := by
  have C:Grow (fun a:PriceCase h k=>a.col.seq.1.length):=growNames.1.mono fun _=>Nat.le_add_right ..
  have K:=@growD h k;dsimp only [Grow,columnAllowance];meter_poly
theorem physicalCol_values [Nonempty a.z.2.key.Cells] (j i:ℕ) (u x y:a.z.2.key.Points (X:=Fin a.n)) :
    let T:=(a.w.toCode p scr a.o List.mem_finRange).scales
    (a.baseFrom p scr s L N j x y).1=T.coor.base j x y ∧
    (a.extraFrom p scr s L N j i u x y).1=T.coor.extra j i u x y ∧
    ∀j e r,(a.stripFrom p scr s L j e r).1=T.columns j e r := by
  have K:=a.w.stored_clock_reads p scr a.o List.mem_finRange s.col L s.degreeMax N s.width j i u x y
  exact ⟨K.1,K.2,fun j e r=>a.w.stored_strip_read p scr a.o List.mem_finRange s.col L s.width j e r⟩
theorem physicalCol_fee (j i:ℕ) (u x y:a.z.2.key.Points (X:=Fin a.n)):
    let A:=a.colWitness p scr;let S:=IMG
    (a.baseFrom p scr S A.2.1 A.2.2 j x y).2≤a.columnAllowance ∧
    (a.extraFrom p scr S A.2.1 A.2.2 j i u x y).2≤a.columnAllowance ∧
    ∀j e r,(a.stripFrom p scr S A.2.1 j e r).2≤a.columnAllowance := by
  let A:=a.colWitness p scr;let S:=IMG
  have f:=a.w.stored_clock_fees a.z.2.key.standardPrint List.mem_finRange S.col A.2.1 S.degreeMax A.2.2 S.width j i u x y
  have D:S.degreeMax≤a.d:=(Nat.sub_le ..).trans a.caps.level.1
  have W:S.width=a.d:=rfl
  have C:S.col=a.col.seq.1:=rfl
  unfold columnAllowance
  have Q (r:ℕ) (R:r≤3*S.degreeMax+6+(1+S.col.length*(S.width+4)+3)+3):
      r≤2*(3*a.d+6)+(1+a.col.seq.1.length*(a.d+4)+3)+5:=by rw [C,W] at R;omega
  refine ⟨Q _ f.1,?_,?_⟩
  · have Z:=f.2;rw [C,W] at Z;omega
  · intro j e r
    have Z:= (a.w.storedAddress_spec a.z.2.key.standardPrint List.mem_finRange S.col A.2.1 S.width
      (.inr (j,⟨e,r⟩))).2
    exact Q _ (by omega)
#print axioms physicalCol_values
#print axioms physicalCol_fee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
