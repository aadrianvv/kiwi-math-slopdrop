import KiwiLean.R412.SearchTerminalChartCandidate
import KiwiLean.R412.SearchTerminalChartUniformCost
import KiwiLean.R412.SearchTerminalDisplayCost

/-! Composition of the exact chart candidate, including the actual
cut point, owner predicates, port test, and returned-word width. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open Adaptive
variable {n e l M slots v f j : ℕ}

theorem chartCandidate_work (s : FormCells (Fin e) v f j)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (tag : Fin n→Bool×ℕ) (port : Fin e→Fin n→Bool×ℕ)
    (index : Fin slots→Slots (Fin n) (Fin e) l M) (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (x : Fin n)
    (S K W L : ℕ)
    (hL : CertifiedTape longer.1)
    (hc : ∀ i,Short S ((cellCuts s len amp longer).cost i).1.read)
    (cc : ∀ i,((cellCuts s len amp longer).cost i).2≤K)
    (cs : ∀ i y,((cellCuts s len amp longer).side i y).2≤K)
    (hz : ∀ i,CertifiedTape (chartScore s len score amp longer d paint forbid index draw grid x i).1)
    (hshort : ∀ i,Short S (chartScore s len score amp longer d paint forbid index draw grid x i).1.read)
    (cz : ∀ i,(chartScore s len score amp longer d paint forbid index draw grid x i).2≤K)
    (ct : (tag x).2≤L) (cr : (cellReverse s s.g).2≤L) (cp : ∀ i,(port i x).2≤L)
    (cb : (cellBase s s.g).2≤L)
    (sh : PaidBound W L (terminalShift (cellBack s s.g) (cellReverse s s.g) amp (cellLength s len s.g) longer))
    (nom : PaidBound W L (timesPaid amp (score (cellBase s s.g).1 x))) :
    (chartCandidate s len score amp longer d paint forbid tag port index draw grid x).2≤
      candidateBill v f j e S K W L+L+3 ∧
    ∀ q,(chartCandidate s len score amp longer d paint forbid tag port index draw grid x).1=some q→q.width≤stageW (CutTape.baseW f S) 7 := by
  let Q:=cellCuts s len amp longer
  let z:=chartScore s len score amp longer d paint forbid index draw grid x
  let b:=cellBase s s.g
  let shift:=terminalShift (cellBack s s.g) (cellReverse s s.g) amp (cellLength s len s.g) longer
  let nominal:=timesPaid amp (score b.1 x)
  have C:=terminalCandidate_work Q z (tag x) (fun e=>port e x) b.1 (cellReverse s s.g) shift nominal S K W L
    (cellCuts_cert s len amp longer hL) hc cc cs hz hshort cz ct cr cp sh.1 sh.2 nom.1 nom.2
  constructor
  · exact Nat.add_le_add_right (Nat.add_le_add C cb) 3
  · intro q hq
    exact terminalCandidate_width Q z (tag x) (fun e=>port e x) b.1 (cellReverse s s.g) shift nominal S K
      (cellCuts_cert s len amp longer hL) hc cc cs hz hshort cz q hq

#print axioms chartCandidate_work
end KiwiLean.R412.BitWork
