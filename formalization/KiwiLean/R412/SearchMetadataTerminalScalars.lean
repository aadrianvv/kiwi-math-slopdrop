import KiwiLean.R412.SearchMetadataTerminalMeters
import KiwiLean.R412.SearchMetadataOriginalPage
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 150000
set_option quotPrecheck false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive BitWork ForestMeter
private theorem normalizedWith (u:Fraction×ℕ) (t:ℕ) (W:u.1.width≤t)
    (F:u.2≤Snapshot.fetchFee t t+(3*t+7)+t+3):
    PaidBound (t+1) (normalizedCap t) (normalizedRead u) :=normalizedRead_fee u t _ W F
namespace PriceCase
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
local notation "PG" => a.originalPage p scr
local notation "S" => (PG).img
local notation "D" => ((S).ordinals (PG).keys).1
local notation "C" => a.w.toCode p scr a.o List.mem_finRange
local notation "Z" => ((S).testDesk D ((C).l+1)).1
theorem terminal_header_span :
  ((Z).names.data.length≤a.terminalSize) ∧ (S).width≤a.terminalSize ∧ (C).l+3≤a.terminalSize ∧
  4096*(C).j+2≤a.terminalSize ∧ a.scalarBudget+3≤a.terminalSize ∧
  Fintype.card a.z.2.key.Cells≤a.terminalSize ∧ scr.1.val≤a.terminalSize :=by
  have H:=a.terminal_components;have W:=a.metadata_live_sizes p scr
  have L:=a.preflightHead_actual p scr
  have K:=finiteFlags_le a.z.2.key
  have s:scr.1.val≤finiteFlags h:=(Nat.le_of_lt_succ scr.1.isLt).trans K.2.2.2
  have J:(C).l+1=a.preflightHead.1.l+1:=congrArg (·+1) L.2.1.symm
  have T:(Z).names.data.length=scr.1.val*((C).l+1):=a.testNames_length p scr
  refine ⟨?_,?_,?_,?_,H.2.1,K.1.trans H.2.2.2.2.1,s.trans H.2.2.2.2.1⟩
  · rw [T,J];exact (Nat.mul_le_mul_right _ s).trans H.2.2.2.2.2.1
  · exact (a.actual_lookup_extent p scr).k.trans H.1
  · exact (congrArg (·+3) L.2.1.symm).le.trans H.2.2.2.1
  · exact (congrArg (fun x=>4096*x+2) L.1.symm).le.trans H.2.2.1
theorem terminal_static_scalars :
    (∀i,PaidBound (a.terminalSize+1) (normalizedCap a.terminalSize)
      (normalizedRead (pairWidth (Z).names (S).width i))) ∧
    PaidBound (a.terminalSize+1) (normalizedCap a.terminalSize) (normalizedRead ((S).density,(S).density.width+3)) ∧
    PaidBound (a.terminalSize+1) (normalizedCap a.terminalSize) (normalizedRead ((S).bRat,(S).bRat.width+3)) ∧
    PaidBound (a.terminalSize+1) (normalizedCap a.terminalSize) (normalizedRead ((S).delta,(S).delta.width+3)) ∧
    PaidBound (a.terminalSize+1) (normalizedCap a.terminalSize) (normalizedRead ((S).K,(S).K.width+3)):=by
  let t:=a.terminalSize
  have A:=a.terminal_header_span p scr
  have raw (z:Fraction) (u:z.width≤a.scalarBudget):PaidBound (t+1) (normalizedCap t) (normalizedRead (z,z.width+3)):=by
    have H:a.scalarBudget+3≤t:=A.2.2.2.2.1
    exact normalizedWith _ t (by change z.width≤t;omega) (by change z.width+3≤_;omega)
  have valS:=a.all_scalars_fit p scr 0
  refine ⟨?_,raw _ valS.1.2.1,raw _ valS.2.2.1.2.1,raw _ valS.2.2.2.2.1.2.1,raw _ valS.2.1.2.1⟩
  intro i
  have Q:=pairWidth_spec (Z).names (S).width i
  have E:(C).l+3≤t:=A.2.2.1
  have L:(Z).names.data.length≤t:=A.1
  have W:(S).width≤t:=A.2.1
  apply normalizedWith _ t (Q.2.2.1.trans (by omega))
  apply Q.2.2.2.trans
  dsimp only [Snapshot.fetchFee];gcongr;omega
#print axioms terminal_static_scalars
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
