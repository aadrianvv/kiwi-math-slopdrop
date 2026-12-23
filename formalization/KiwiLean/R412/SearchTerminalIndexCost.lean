import KiwiLean.R412.SearchTerminalPhysicalLaneCost
import KiwiLean.R412.SearchTerminalCutCosts

/-! Bit-width and cost of a physical bin key, including negative
floor-to-nat and the real zero-inversion convention. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Adaptive
variable {n : ℕ}

def indexWidth (W : ℕ) := 3*(3*W+3)+3
def indexBill (W K : ℕ) :=
  K+(K+qUnit W+4)+invBill (3*W+1)+qUnit (3*W+2)+200*(3*(3*W+2)+3)^2+3

theorem terminalIndex_work (pos U : Fraction×ℕ) (W K : ℕ) (hW : 6≤W)
    (hp : pos.1.width≤W) (hu : U.1.width≤W) (cp : pos.2≤K) (cu : U.2≤K) :
    (terminalIndex pos U).1.length≤ indexWidth W ∧
    (terminalIndex pos U).2≤ indexBill W K := by
  let d:=timesPaid (bitsOf 4,1) U
  let i:=invQ d.1
  let p:=mulQ pos.1 i.1
  let q:=floorQ p.1
  have C : (bitsOf 4).width≤W := (bitsOf_width (show Within 4 4 from by norm_num [Within])).trans (by omega)
  have D:=raw_prod_width C hu
  have dc:=mulQ_work (bitsOf 4) U.1 C hu
  have dc' : d.2≤K+qUnit W+4:=by change 1+U.2+(mulQ (bitsOf 4) U.1).2+3≤_;omega
  have DW : d.1.width≤3*W+1:=D
  have I:=inv_limits d.1 DW
  have iw : i.1.width≤3*W+2:=by exact I.1
  have hp' : pos.1.width≤3*W+2:=hp.trans (by omega)
  have P:=raw_prod_width hp' iw
  have PC:=mulQ_work pos.1 i.1 hp' iw
  have Q:=floorQ_limits p.1 P
  constructor
  · change (if q.1.minus then [] else q.1.word).length≤_
    split
    · simp
    · have HQ : q.1.word.length≤3*(3*W+2)+3:=Q.1
      unfold indexWidth;omega
  · change pos.2+d.2+i.2+p.2+q.2+3≤_
    have IC : i.2 ≤ invBill (3*W+1):=I.2
    have PC' : p.2≤qUnit (3*W+2):=PC
    have QC : q.2≤200*(3*(3*W+2)+3)^2:=Q.2
    unfold indexBill;omega

theorem keyWord_work (top : Word) (index : Fin n→Word×ℕ) (left right : Fin n)
    (closed : Bool) (x : Fin n) (W K : ℕ) (ht : top.length≤W)
    (hi : ∀ i,(index i).1.length≤W) (hc : ∀ i,(index i).2≤K) :
    (keyWord top index left right closed x).1.length≤W+2 ∧
    (keyWord top index left right closed x).2≤K+25*(W+2)+W+4 := by
  have H:=hi x
  have C:=hc x
  have P:=plus_size (index x).1 [true]
  unfold keyWord
  split
  · simp
  · split
    · dsimp only;constructor <;> omega
    · dsimp only
      obtain ⟨len,fee⟩:=P
      simp only [List.length_cons,List.length_nil,Nat.zero_add] at len fee
      constructor
      · rw [len];omega
      · omega

#print axioms terminalIndex_work
#print axioms keyWord_work
end KiwiLean.R412.BitWork
