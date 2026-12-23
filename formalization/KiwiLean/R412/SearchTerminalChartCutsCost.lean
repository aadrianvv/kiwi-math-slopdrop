import KiwiLean.R412.SearchTerminalChartCost
import KiwiLean.R412.SearchTerminalNameCost

/-! Exact local edge arithmetic and the original frozen side-list scan. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Perturbation.Exact Routing.Diagram.Search.StaticMeter Routing.Diagram.Search.ForestMeter
open Adaptive
variable {e v f j : ℕ}

theorem cellShift_work (s : FormCells (Fin e) v f j)
    (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ) (i : Fin f)
    (W K : ℕ) (hw : 3≤W)
    (wa : amp.1.width≤W) (wl : longer.1.width≤W) (wlen : ∀ i,(len i).1.width≤W)
    (ca : amp.2≤K) (cl : longer.2≤K) (cb : ∀ i,(cellBase s i).2≤K)
    (ck : ∀ i,(cellBack s i).2≤K) (cr : ∀ i,(cellReverse s i).2≤K)
    (clen : ∀ i,(len i).2≤K) :
    StageBound W (2*K+2) 4 (terminalShift (cellBack s i) (cellReverse s i) amp (cellLength s len i) longer) := by
  have B:=cb i
  have L:=clen (cellBase s i).1
  have hL : (cellLength s len i).2≤2*K+2 := by change (cellBase s i).2+(len (cellBase s i).1).2+2≤_;omega
  exact terminalShift_bound _ _ _ _ _ W (2*K+2) (by omega)
    ((ck i).trans (by omega)) ((cr i).trans (by omega))
    ⟨wa,ca.trans (by change K≤2*K+2;omega)⟩ ⟨wlen _,hL⟩ ⟨wl,cl.trans (by change K≤2*K+2;omega)⟩

theorem cellCuts_work (s : FormCells (Fin e) v f j)
    (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ) (i : Fin f)
    (W K : ℕ) (hw : 3≤W)
    (wa : amp.1.width≤W) (wl : longer.1.width≤W) (wlen : ∀ i,(len i).1.width≤W)
    (ca : amp.2≤K) (cl : longer.2≤K) (cb : ∀ i,(cellBase s i).2≤K)
    (ck : ∀ i,(cellBack s i).2≤K) (cf : ∀ i,(cellFront s i).2≤K)
    (clen : ∀ i,(len i).2≤K) :
    StageBound W (2*K+2) 5 ((cellCuts s len amp longer).cost i) := by
  have B:=cb i
  have L:=clen (cellBase s i).1
  have hL : (cellLength s len i).2≤2*K+2 := by change (cellBase s i).2+(len (cellBase s i).1).2+2≤_;omega
  exact terminalCutCost_bound _ _ _ _ _ W (2*K+2) (by omega)
    ((ck i).trans (by omega)) ((cf i).trans (by omega))
    ⟨wa,ca.trans (by change K≤2*K+2;omega)⟩ ⟨wlen _,hL⟩ ⟨wl,cl.trans (by change K≤2*K+2;omega)⟩

theorem cellSide_work (s : FormCells (Fin e) v f j)
    (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ) (i : Fin f) (x : Fin v) :
    ((cellCuts s len amp longer).side i x).2≤3*s.side.length+1 :=
  pegRead_work false (i,x) s.side

#print axioms cellShift_work
#print axioms cellCuts_work
#print axioms cellSide_work
end KiwiLean.R412.BitWork
