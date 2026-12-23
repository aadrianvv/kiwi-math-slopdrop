import KiwiLean.R412.SearchTapeDecisionWorkOnly
import KiwiLean.R412.SearchStaticGrowthCircuit
/-! Evaluate the complete polynomial decision-time bill in a typed
natural circuit. Each gate carries exactly the numeric value of its own
real bit-work bound, so sharing does not cause exponential elaboration. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork.DigitalGrowth
open Adaptive Adaptive.ExactLP Adaptive.Rescale Routing.Diagram.Search.StaticMeter
variable {α:Type} {size:α→ℕ}

def bound_qUnit (w:Growing size):Growing size:=by
  let out:Growing size:=40000*(w+2)^3
  exact ⟨fun i=>qUnit (w.read i),out.bound⟩

def bound_normCharge (B:Growing size):Growing size:=by
  let k := 10*(B+2)
  let out:Growing size:=3*bound_qUnit k+5*(3*k+2)+16
  exact ⟨fun i=>normCharge (B.read i),out.bound⟩

def bound_vertexBits (m n s:Growing size):Growing size:=by
  let out:Growing size:=m*(m+n+2*s*(m+2))
  exact ⟨fun i=>Adaptive.vertexBits (m.read i) (n.read i) (s.read i),out.bound⟩

def bound_slackBits (m n s:Growing size):Growing size:=by
  let out:Growing size:=bound_vertexBits (m+1) (n+(m+1+(m+1))) (1+s+(1+s))
  exact ⟨fun i=>Adaptive.ExactLP.slackBits (m.read i) (n.read i) (s.read i),out.bound⟩

def bound_budget (m n s:Growing size):Growing size:=by
  let out:Growing size:=s+2+(m+1)+(m+1)+(bound_slackBits m n s+1)
  exact ⟨fun i=>Adaptive.ExactLP.budget (m.read i) (n.read i) (s.read i),out.bound⟩

def bound_rowCount (m n:Growing size):Growing size:=by
  let out:Growing size:=n + (m+1+(m+1))
  exact ⟨fun i=>Adaptive.ExactLP.rowCount (m.read i) (n.read i),out.bound⟩

def bound_matrixBits (m n s:Growing size):Growing size:=by
  let out:Growing size:=s*(m+1)*n + (bound_slackBits m n s + 1) + (s+2+(m+1))
  exact ⟨fun i=>Adaptive.ExactLP.matrixBits (m.read i) (n.read i) (s.read i),out.bound⟩

def bound_rounds (n L:Growing size):Growing size:=by
  let out:Growing size:=256 * ((2*L+2)*n+1)
  exact ⟨fun i=>Adaptive.Rescale.rounds (n.read i) (L.read i),out.bound⟩

def bound_grid (m K:Growing size):Growing size:=by
  let out:Growing size:=8*K*(m+1)
  exact ⟨fun i=>Adaptive.Rescale.grid (m.read i) (K.read i),out.bound⟩

def bound_passes (n K:Growing size):Growing size:=by
  let out:Growing size:=(32*n*K)^2
  exact ⟨fun i=>Adaptive.Rescale.passes (n.read i) (K.read i),out.bound⟩

def bound_stepDen (m K:Growing size):Growing size:=by
  let out:Growing size:=16 * bound_grid m K * bound_grid m K
  exact ⟨fun i=>Adaptive.Rescale.stepDen (m.read i) (K.read i),out.bound⟩

def bound_dotCharge (m w:Growing size):Growing size:=by
  let out:Growing size:=(1+m*(4*m+9))+(2+m*(2*bound_qUnit w+6))+(m+1)*(m+2)+4
  exact ⟨fun i=>dotCharge (m.read i) (w.read i),out.bound⟩

def bound_termBill (w:Growing size):Growing size:=by
  let out:Growing size:=2*bound_qUnit (3*w+1)+3
  exact ⟨fun i=>termBill (w.read i),out.bound⟩

def bound_roundBudget (w:Growing size):Growing size:=by
  let out:Growing size:=bound_qUnit w+200*(3*w+3)^2+(500*(3*w+5)^3+3)+4
  exact ⟨fun i=>roundBudget (w.read i),out.bound⟩

def bound_scaledBill (m w:Growing size):Growing size:=by
  let out:Growing size:=1+m*(2*m+bound_qUnit w+7)+(m+1)*(m+2)+3
  exact ⟨fun i=>scaledBill (m.read i) (w.read i),out.bound⟩

def bound_normWidth (m B L:Growing size):Growing size:=by
  let out:Growing size:=B+B+m+L+4
  exact ⟨fun i=>normWidth (m.read i) (B.read i) (L.read i),out.bound⟩

def bound_normBill (m B L:Growing size):Growing size:=by
  let w := bound_normWidth m B L
  let out:Growing size:=bound_dotCharge m w+(2+(L+1)*bound_normCharge (w+(L+1)+2))+bound_scaledBill m w+3
  exact ⟨fun i=>normBill (m.read i) (B.read i) (L.read i),out.bound⟩

def bound_passWidth (m B T:Growing size):Growing size:=by
  let out:Growing size:=B+B+(m+(1+(T+1)))+1
  exact ⟨fun i=>passWidth (m.read i) (B.read i) (T.read i),out.bound⟩

def bound_startPass (m:Growing size):Growing size:=by
  let out:Growing size:=1+m*4+(m+1)*(m+2)+3+1
  exact ⟨fun i=>startPass (m.read i),out.bound⟩

def bound_addCost (m w:Growing size):Growing size:=by
  let out:Growing size:=1+m*(4*m+bound_qUnit w+10)+(m+1)*(m+2)+3
  exact ⟨fun i=>addCost (m.read i) (w.read i),out.bound⟩

def bound_probeCost (m w:Growing size):Growing size:=by
  let out:Growing size:=bound_dotCharge m w+4+5*w+3
  exact ⟨fun i=>probeCost (m.read i) (w.read i),out.bound⟩

def bound_passBill (m R B T:Growing size):Growing size:=by
  let w := bound_passWidth m B T
  let out:Growing size:=(1+R*(bound_probeCost m w+4))+bound_addCost m w+4
  exact ⟨fun i=>passBill (m.read i) (R.read i) (B.read i) (T.read i),out.bound⟩

def bound_pivotBill (R T E:Growing size):Growing size:=by
  let out:Growing size:=1+R*((1+T*(E+3))+(2*T+2)+4)
  exact ⟨fun i=>pivotBill (R.read i) (T.read i) (E.read i),out.bound⟩

def bound_gridRoundBill (m b:Growing size):Growing size:=by
  let out:Growing size:=1+m*(2*m+bound_roundBudget b+7)+(m+1)*(m+2)+3
  exact ⟨fun i=>gridRoundBill (m.read i) (b.read i),out.bound⟩

def bound_contractBill (m b:Growing size):Growing size:=by
  let out:Growing size:=bound_dotCharge m b+bound_qUnit b+ (1+m*(4*m+bound_termBill (3*b+1)+10)+(m+1)*(m+2)+3)+4
  exact ⟨fun i=>contractBill (m.read i) (b.read i),out.bound⟩

def bound_mixedWidth (m B C s t:Growing size):Growing size:=by
  let out:Growing size:=(B+C)+(B+C)+(m+(s+t))+5
  exact ⟨fun i=>mixedWidth (m.read i) (B.read i) (C.read i) (s.read i) (t.read i),out.bound⟩

def bound_scanBill (m R B L K T E:Growing size):Growing size:=by
  let nr:=1+R*(bound_normBill m B L+5)
  let run:=bound_startPass m+T*bound_passBill m R B T
  let check:=1+R*(bound_probeCost m (bound_passWidth m B T)+4)
  let pivot:=bound_pivotBill R T E+3
  let round:=bound_gridRoundBill m (B+bound_grid m K+3)
  let shrink:=1+R*(bound_contractBill m (bound_mixedWidth m B (bound_grid m K) 0 2)+5)
  let out:Growing size:=nr+run+check+pivot+round+shrink+9
  exact ⟨fun i=>scanBill (m.read i) (R.read i) (B.read i) (L.read i) (K.read i) (T.read i) (E.read i),out.bound⟩

def bound_initWidth (m N s:Growing size):Growing size:=by
  let out:Growing size:=s+2+(m+1)+(bound_slackBits m N s+1)+4
  exact ⟨fun i=>initWidth (m.read i) (N.read i) (s.read i),out.bound⟩

def bound_affineBill (m b:Growing size):Growing size:=by
  let out:Growing size:=1+(m+1)*(4*(m+1)+bound_qUnit b+bound_qUnit (3*b+2)+15)+(m+2)*(m+3)+3
  exact ⟨fun i=>affineBill (m.read i) (b.read i),out.bound⟩

def bound_outputMatrixBill (m R N s:Growing size):Growing size:=by
  let q:=bound_affineBill m (bound_initWidth m N s)
  let out:Growing size:=(1+R*((q+2)+3))+(1+(m+1)*((q+3)+3))+(1+(m+1)*((q+3)+3))+ R+(m+2)^2+(s+2+(m+1))+(bound_slackBits m N s+1)+12
  exact ⟨fun i=>outputMatrixBill (m.read i) (R.read i) (N.read i) (s.read i),out.bound⟩

def bound_digitalBill (m R N s E:Growing size):Growing size:=by
  let r:=bound_rowCount m N
  let L:=bound_budget m N s
  let K:=bound_rounds r L
  let B:=bound_matrixBits m N s+K*bound_stepDen (m+1) K
  let out:Growing size:=(bound_outputMatrixBill m R N s)+32*(bound_grid (m+1) K+2)^2+ (1+K*bound_scanBill (m+1) (R+((m+1)+(m+1))) B L K (bound_passes r K) E)+8
  exact ⟨fun i=>digitalBill (m.read i) (R.read i) (N.read i) (s.read i) (E.read i),out.bound⟩

#print axioms bound_digitalBill
end KiwiLean.R412.BitWork.DigitalGrowth
