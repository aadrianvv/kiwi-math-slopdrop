import KiwiLean.R412.SearchMetadataPanelForms
import KiwiLean.R412.SearchTerminalName
import KiwiLean.R412.SearchTerminalSharing

/-! Real fixed-host chart cells produced by the finite panel dictionary.
Read costs, orientations and all incidence data are computed from the
same frozen form that the mathematical Name interpreter uses. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation.Exact Routing.Diagram.Search.StaticMeter Routing.Diagram.Search.ForestMeter
variable {E X : Type} {v f j : ℕ}

def cellBase (s : FormCells E v f j) (i : Fin f) := pegRead s.firstEdge i s.base
def cellBack (s : FormCells E v f j) (i : Fin f) := pegRead false i s.back
def cellFront (s : FormCells E v f j) (i : Fin f) := pegRead false i s.front
def cellReverse (s : FormCells E v f j) (i : Fin f) := pegRead false i s.reverse

def cellLength (s : FormCells E v f j) (length : E→Fraction×ℕ) (i : Fin f) :=
  let b:=cellBase s i
  let l:=length b.1
  (l.1,b.2+l.2+2)

def cellScore (s : FormCells E v f j) (score : E→X→Fraction×ℕ) (x : X) (i : Fin f) :=
  let b:=cellBase s i
  let a:=score b.1 x
  (a.1,b.2+a.2+2)

def cellCuts (s : FormCells E v f j) (length : E→Fraction×ℕ) (amp longer : Fraction×ℕ) : CutTape v f j :=
  ⟨fun i x=>pegRead false (i,x) s.side,
   fun i=>terminalCutCost (cellBack s i) (cellFront s i) amp (cellLength s length i) longer,
   s.root,fun k=>(pegRead s.root k s.leaf).1,fun i=>(pegRead s.root i s.u).1,
   fun i=>(pegRead s.root i s.v).1,s.g,s.a,s.b⟩

def cellInitial (s : FormCells E v f j) (length : E→Fraction×ℕ) (score : E→X→Fraction×ℕ)
    (amp longer : Fraction×ℕ) (x : X) (i : Fin f) :=
  terminalInitial (cellBack s i) (cellReverse s i) amp (cellLength s length i) longer (cellScore s score x i)

theorem cellCuts_read (s : FormCells E v f j) (length : E→Fraction×ℕ) (score : E→X→Fraction×ℕ)
    (amp longer : Fraction×ℕ) (forbid : E→Finset X) (tag : X→Bool)
    (hl : CertifiedTape longer.1) :
    let S : Signals X E:=⟨fun e x=>(score e x).1.read,fun e=>(length e).1.read,forbid,amp.1.read,longer.1.read⟩
    let A:=PanelForms.interpret (thawForm s) tag
    (cellCuts s length amp longer).mathCuts=A.cuts S := by
  dsimp only
  unfold cellCuts CutTape.mathCuts Name.cuts
  congr 1
  funext i
  rw [(terminalCutCost_spec (cellBack s i) (cellFront s i) amp (cellLength s length i) longer hl).2]
  rfl

theorem cellInitial_read (s : FormCells E v f j) (length : E→Fraction×ℕ) (score : E→X→Fraction×ℕ)
    (amp longer : Fraction×ℕ) (forbid : E→Finset X) (tag : X→Bool) (x : X) (i : Fin f)
    (hl : CertifiedTape longer.1) :
    let S : Signals X E:=⟨fun e x=>(score e x).1.read,fun e=>(length e).1.read,forbid,amp.1.read,longer.1.read⟩
    let A:=PanelForms.interpret (thawForm s) tag
    CertifiedTape (cellInitial s length score amp longer x i).1 ∧
    (cellInitial s length score amp longer x i).1.read=(A.channels S).initial x i := by
  exact terminalInitial_spec _ _ _ _ _ _ hl

#print axioms cellCuts_read
#print axioms cellInitial_read
end KiwiLean.R412.BitWork
