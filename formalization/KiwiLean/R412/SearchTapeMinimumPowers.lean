import KiwiLean.R412.SearchTapeMinimum
import KiwiLean.R412.SearchTapeDigitalPowers
/-! Typed polynomial-size circuits for the whole bounded-denominator inversion,
exact locking and real decision subroutine. All repeated gates remain shared. -/
set_option autoImplicit false
set_option maxHeartbeats 130000
namespace KiwiLean.R412.BitWork.DigitalGrowth
open Adaptive Adaptive.ExactLP Routing.Diagram.Search.StaticMeter
variable {α:Type} {size:α→ℕ}

def bound_invBill (w:Growing size):Growing size:=by
  let out:Growing size:=500*(w+2)^3+3
  exact ⟨fun i=>invBill (w.read i),out.bound⟩

def bound_gapBill (w:Growing size):Growing size:=by
  let out:Growing size:=bound_qUnit w+bound_invBill (3*w+2)+3
  exact ⟨fun i=>gapBill (w.read i),out.bound⟩

def bound_headBill (w:Growing size):Growing size:=by
  let v:=w+6
  let out:Growing size:=200*(w+2)^2+2+25*(w+4)+2*bound_invBill v+3*(bound_qUnit v+5*(3*v+2)+7)+2*bound_gapBill v+12
  exact ⟨fun i=>headBill (w.read i),out.bound⟩

def bound_shiftBudget (w:Growing size):Growing size:=by
  let out:Growing size:=1+w*(100*(w+w+2))+70*(4*w+1)+(500*(3*w+3)^3+3)+5
  exact ⟨fun i=>shiftBudget (w.read i),out.bound⟩

def bound_backWidth (w j:Growing size):Growing size:=by
  let out:Growing size:=(j+1)*(4*w+12)
  exact ⟨fun i=>backWidth (w.read i) (j.read i),out.bound⟩

def bound_recoveryBill (w J:Growing size):Growing size:=by
  let out:Growing size:=bound_headBill w+bound_invBill (bound_backWidth w J)+bound_shiftBudget (bound_backWidth w J+1)+5
  exact ⟨fun i=>recoveryBill (w.read i) (J.read i),out.bound⟩

def bound_cutBill (J K:Growing size):Growing size:=by
  let out:Growing size:=25*(2*J+6)+(500*(2*J+7)^3+3+2*J+4)+K+25*(2*J+8)+5
  exact ⟨fun i=>cutBill (J.read i) (K.read i),out.bound⟩

def bound_programBill (j f K:Growing size):Growing size:=by
  let out:Growing size:=2+j*bound_cutBill j K+25*(2*j+7)+2*(bound_invBill (2*j+6)+2*j+4)+(1+f*bound_recoveryBill (2*(j+3)+1) f)+6
  exact ⟨fun i=>programBill (j.read i) (f.read i) (K.read i),out.bound⟩

def bound_depth (B:Growing size):Growing size:=by
  let out:Growing size:=2*B+3
  exact ⟨fun i=>depth (B.read i),out.bound⟩

def bound_valueBits (m n s:Growing size):Growing size:=by
  let out:Growing size:=s*m+bound_vertexBits m n s+(s+m)
  exact ⟨fun i=>valueBits (m.read i) (n.read i) (s.read i),out.bound⟩

def bound_queryBits (m n s:Growing size):Growing size:=by
  let b:=bound_depth (bound_valueBits m n s)+3
  let d:=b+2+(b+2+1)
  let out:Growing size:=s+(d+(s+m)+(d+(s+m)))
  exact ⟨fun i=>queryBits (m.read i) (n.read i) (s.read i),out.bound⟩

def bound_exactWordBill (B K:Growing size):Growing size:=by
  let out:Growing size:=bound_programBill (bound_depth B) (2*(B+4)) K
  exact ⟨fun i=>exactWordBill (B.read i) (K.read i),out.bound⟩

def bound_exactWordWidth (B:Growing size):Growing size:=by
  let out:Growing size:=bound_backWidth (2*(bound_depth B+3)+1) (2*(B+4))
  exact ⟨fun i=>exactWordWidth (B.read i),out.bound⟩

def bound_unscaleBill (k w:Growing size):Growing size:=by
  let out:Growing size:=bound_qUnit (w+3)+bound_qUnit (3*(w+3)+2+k+1)+2*k+5
  exact ⟨fun i=>unscaleBill (k.read i) (w.read i),out.bound⟩

def bound_lockBill (m r p t s:Growing size):Growing size:=by
  let out:Growing size:=((1+p*5)+(1+t*(2*t+8))+p+(t+1)*(t+2)+5)+bound_digitalBill m (p+t) (r+t) s (2*(r+t+m+1)+5)+t+5
  exact ⟨fun i=>lockBill (m.read i) (r.read i) (p.read i) (t.read i) (s.read i),out.bound⟩

def bound_testFaceBill (m r p a s:Growing size):Growing size:=by
  let out:Growing size:=bound_unscaleBill (s+m) (bound_depth (bound_valueBits m r s)+4)+bound_lockBill m r p (a+1) (bound_queryBits m r s)+2*a+5
  exact ⟨fun i=>testFaceBill (m.read i) (r.read i) (p.read i) (a.read i) (s.read i),out.bound⟩

#print axioms bound_testFaceBill
end KiwiLean.R412.BitWork.DigitalGrowth
