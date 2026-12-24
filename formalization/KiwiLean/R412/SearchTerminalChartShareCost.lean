import KiwiLean.R412.SearchTerminalChartShare
import KiwiLean.R412.SearchTerminalChartCutsCost
import KiwiLean.R412.SearchTerminalSharingCost

/-! Cost of the actual sharing verifier at each named chart, including
the two literal point tests, signed slot comparisons and shield scans. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open Adaptive
variable {n e l M slots v f j : ℕ}

def chartShieldBill (n W K : ℕ) :=
  K+(1+n*(K+(1+n*(shieldPairBill W K+3))+6))+3+K+3

theorem chartShield_work (s : FormCells (Fin e) v f j) (d : Fin n→Fin n→Fraction×ℕ) (C : Fraction)
    (tag : Fin n→Bool×ℕ) (forbid : Fin e→Fin n→Bool×ℕ) (aux : Fin n→Bool×ℕ) (x : Fin n)
    (W K : ℕ) (wd : ∀ x y,(d x y).1.width≤W) (wC : C.width≤W)
    (cd : ∀ x y,(d x y).2≤K) (ca : ∀ x,(aux x).2≤K)
    (cf : ∀ i x,(forbid i x).2≤K) (ct : ∀ x,(tag x).2≤K)
    (cb : ∀ i,(cellBase s i).2≤K) :
    (chartShield s d C tag forbid aux x).2≤chartShieldBill n W K := by
  let b:=cellBase s s.g
  have H:=terminalShield_work d C tag (forbid b.1) aux x W K wd wC cd ca (cf b.1) ct
  have B : b.2≤K:=cb s.g
  change (terminalShield d C tag (forbid b.1) aux x).2+b.2+3≤_
  unfold chartShieldBill
  omega

theorem chartShare_work (s : FormCells (Fin e) v f j)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ) (C : Fraction) (width : Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (tag aux : Fin n→Bool×ℕ) (index : Fin slots→Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (x y : Fin n)
    (S K W L T : ℕ)
    (hL : CertifiedTape longer.1)
    (hc : ∀ i,Short S ((cellCuts s len amp longer).cost i).1.read)
    (cc : ∀ i,((cellCuts s len amp longer).cost i).2≤K)
    (cs : ∀ i x,((cellCuts s len amp longer).side i x).2≤K)
    (hz : ∀ x i,CertifiedTape (chartScore s len score amp longer d paint forbid index draw grid x i).1)
    (hshort : ∀ x i,Short S (chartScore s len score amp longer d paint forbid index draw grid x i).1.read)
    (cz : ∀ x i,(chartScore s len score amp longer d paint forbid index draw grid x i).2≤K)
    (wr : width.1.width≤W) (cr : width.2≤L)
    (ht : ∀ x,(chartShield s d C tag forbid aux x).2≤T) :
    (chartShare s len score amp longer d C width paint forbid tag aux index draw grid x y).2≤
      terminalShareBill f j S K W L T :=
  terminalSharing_work (cellCuts s len amp longer) (chartScore s len score amp longer d paint forbid index draw grid)
    (chartShield s d C tag forbid aux) width x y S K W L T (cellCuts_cert s len amp longer hL) hc cc cs hz hshort cz wr cr ht

#print axioms chartShield_work
#print axioms chartShare_work
end KiwiLean.R412.BitWork
