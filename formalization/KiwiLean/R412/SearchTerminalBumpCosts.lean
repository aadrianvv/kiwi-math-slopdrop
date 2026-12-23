import KiwiLean.R412.SearchTerminalBumpWires
import KiwiLean.R412.SearchTerminalRateCost
import KiwiLean.R412.SearchTerminalSignalCost

/-! Polynomial cost of the real paint fence and generated dyadic
cap. Its exponent is a level index, so only that many binary digits
are allocated; no enumeration of 2^level values occurs. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact
open Adaptive
variable {n e l M : ℕ}

theorem fenceWire_work (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ)
    (forbid : Fin e→Fin n→Bool×ℕ) (base : Fin e) (s : Slots (Fin n) (Fin e) l M) (x : Fin n)
    (K L : ℕ) (hp : ∀ j i x,(paint j i x).2≤K) (hf : ∀ i x,(forbid i x).2≤L) :
    (fenceWire paint forbid base s x).2≤K+L+n+3 := by
  have P:=hp s.2.1 s.2.2.1 x
  have F:=hf base x
  change (paint s.2.1 s.2.2.1 x).2+(forbid base x).2+n+3≤_
  omega

def capInputW (l M : ℕ) := l+M+8
def capInputK (l M : ℕ) := l+M+9+intTapeBill M 1+invBill (l+4)+5
def capOutputW (l M : ℕ) := 3*(growW (capInputW l M)+1)+1
def capOutputK (l M : ℕ) := capInputK l M+growK (capInputW l M) (capInputK l M)+quotCap (growW (capInputW l M))+3

theorem capWire_work (j : Fin (l+4)) (M : ℕ) :
    (capWire j M).1.width≤capOutputW l M ∧ (capWire j M).2≤capOutputK l M := by
  let W:=capInputW l M
  let K:=capInputK l M
  let raw : Fraction:=⟨⟨false,terminalHighBit j.val⟩,terminalHighBit 3⟩
  let scale:=capScale j
  let den:=capDen M
  have jh:=j.isLt
  have R : raw.width≤l+4:=by
    change max (terminalHighBit j.val).length (terminalHighBit 3).length≤l+4
    rw [terminalHighBit_width,terminalHighBit_width]
    exact max_le (by omega) (by omega)
  have S:=certifyRead_work (raw,j.val+5) (l+4) (l+8) R (by omega)
  have sw₀ : scale.1.width≤l+5:=by simpa only [scale,capScale,raw] using S.1
  have sw : scale.1.width≤W:=sw₀.trans (by unfold W capInputW;omega)
  have sc₀ : scale.2≤l+8+invBill (l+4)+3:=by simpa only [scale,capScale,raw] using S.2
  have sc : scale.2≤K:=sc₀.trans (by unfold K capInputK;omega)
  have T:=intTape_work (M,1) M 1 le_rfl le_rfl
  have tw : (intTape (M,1)).1.width≤W:=T.1.trans (by unfold W capInputW;omega)
  have tc : (intTape (M,1)).2≤K:=T.2.trans (by unfold K capInputK;omega)
  have E : PaidBound W K (bitsOf 8,1) := by
    refine ⟨(bitsOf_width (show Within 4 8 from by norm_num [Within])).trans (by unfold W capInputW;omega),?_⟩
    unfold K capInputK;omega
  have D:=bound_times E ⟨tw,tc⟩
  have dw : den.1.width≤growW W:=by simpa only [den,capDen] using D.1
  have dc : den.2≤growK W K:=by simpa only [den,capDen] using D.2
  have P:=quotQ_cost (sw.trans (by unfold growW;omega)) dw
  unfold capWire quotientPaid
  dsimp only
  refine ⟨P.1,?_⟩
  change scale.2+den.2+(quotQ scale.1 den.1).2+3≤_
  have PC : (quotQ scale.1 den.1).2≤quotCap (growW W):=P.2
  change scale.2≤capInputK l M at sc
  change den.2≤growK (capInputW l M) (capInputK l M) at dc
  change (quotQ scale.1 den.1).2≤quotCap (growW (capInputW l M)) at PC
  unfold capOutputK
  omega

#print axioms capWire_work
end KiwiLean.R412.BitWork
