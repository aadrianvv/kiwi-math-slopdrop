import KiwiLean.R412.SearchTerminalScriptGuard
import KiwiLean.R412.SearchTerminalWeightCost
import KiwiLean.R412.SearchTerminalScriptPricesCost

/-! Composition bound including actual local-price count scans,
all-center density tests, and all finite pair-sharing checks. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open Adaptive
variable {n e l M slots a h : ℕ} {B : Type} [DecidableEq B]

theorem scriptGuard_work (desk : List (Fin a×Option (B×FormBox (Fin e)))) (w : ℕ) (tag : Fin n→B×ℕ)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ) (width : Fin a→Fraction×ℕ)
    (point : Fin h→Fin n→Bool×ℕ) (active : Fin h→Bool×ℕ) (label : Fin h→Fin n×ℕ) (mass : Fin h→Fraction×ℕ)
    (b Δ K : Fraction×ℕ) (N extra : ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (aux : Fin n→Bool×ℕ) (index : Fin slots→Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (F s W T S P Q : ℕ) (hW : 6≤W)
    (hd : ∀ x y,CertifiedTape (d x y).1) (hm : ∀ i,CertifiedTape (mass i).1)
    (hr : ∀ i,CertifiedTape (width i).1)
    (hprice : ∀ i j,CertifiedTape (storedEdgePrice desk w i len amp longer j).1)
    (hmass : ∀ i x,Short s (terminalWeight d point active label (width i) mass x).1.read)
    (wd : ∀ x y,(d x y).1.width≤W) (ww : ∀ i x,(terminalWeight d point active label (width i) mass x).1.width≤W)
    (wr : ∀ i,(width i).1.width≤W) (wp : ∀ i j,(storedEdgePrice desk w i len amp longer j).1.width≤W)
    (wC : (terminalSeparation b Δ (qNat M)).1.width≤W)
    (wB : (qTimes (terminalDensity (qNat M) (qNat N) (qNat e) b Δ) K).1.width≤W)
    (wL : (qPow (qConst 2) l).1.width≤W) (wM : (qNat M).1.width≤W)
    (wk : (pack (natWordQ grid.1)).1.width≤W)
    (wlim : (terminalLimit M N e l a n extra b Δ K).1.width≤W)
    (cd : ∀ x y,(d x y).2≤T) (cw : ∀ i x,(terminalWeight d point active label (width i) mass x).2≤T)
    (cr : ∀ i,(width i).2≤T) (cp : ∀ i j,(storedEdgePrice desk w i len amp longer j).2≤T)
    (he : ∀ i,storedEdgeCount desk w i len amp longer≤F)
    (cs : ∀ i x y,(scriptShare desk w tag i len score amp longer d (terminalSeparation b Δ (qNat M)).1
      (width i) paint forbid aux index draw grid x y).2≤S)
    (hcount : ∀ i,(storedPrices desk w i len amp longer).2≤P)
    (constCost : (terminalSeparation b Δ (qNat M)).2+
      (qTimes (terminalDensity (qNat M) (qNat N) (qNat e) b Δ) K).2+
      (qPow (qConst 2) l).2+(qNat M).2+grid.2+(pack (natWordQ grid.1)).2≤Q)
    (limCost : (terminalLimit M N e l a n extra b Δ K).2+(terminalSeparation b Δ (qNat M)).2≤Q) :
    let out:=scriptGuard desk w tag len score amp longer d width point active label mass
      b Δ K N extra paint forbid aux index draw grid
    out.1.2≤terminalPermitBill n a F s W T+Q+a*(P+2) ∧
    out.2.2≤1+a*((1+n*(crowdedOneBill n s T S W+3))+3)+Q := by
  let wt:=fun i=>terminalWeight d point active label (width i) mass
  let edges:=fun i=>storedEdgeCount desk w i len amp longer
  let price:=fun i=>storedEdgePrice desk w i len amp longer
  let C:=terminalSeparation b Δ (qNat M)
  let bound:=qTimes (terminalDensity (qNat M) (qNat N) (qNat e) b Δ) K
  let lim:=terminalLimit M N e l a n extra b Δ K
  let power:=qPow (qConst 2) l
  let share:=fun i=>scriptShare desk w tag i len score amp longer d C.1 (width i) paint forbid aux index draw grid
  have HC (i : Fin a) (x : Fin n) : CertifiedTape (wt i x).1 :=
    (crowdedSum_spec mass (labelBand d point active label (width i) x) hm).1
  have H:=terminalPermit_work d wt width edges price C.1 bound.1 power.1 (qNat M).1
    (pack (natWordQ grid.1)).1 F s W T hW hd HC hr hprice
      (terminalSeparation_cert ..) (qTimes_cert ..) (qPow_cert ..) (qNat_cert _) (certified_pack _)
      hmass wd ww wr wp wC wB wL wM wk cd cw cr cp he
  have G:=terminalCrowded_work wt share lim.1 s T S W HC hmass cw cs wlim
  have countBound (xs : List (Fin a)) :
      ((xs.map (fun i=>(storedPrices desk w i len amp longer).2+2)).sum)≤xs.length*(P+2) := by
    induction xs with
    | nil=>simp
    | cons i xs ih=>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have h:=hcount i
      omega
  have E:=countBound (List.finRange a)
  rw [List.length_finRange] at E
  constructor
  · change (terminalPermit d wt width edges price C.1 bound.1 power.1 (qNat M).1 (pack (natWordQ grid.1)).1).2+
      C.2+bound.2+power.2+(qNat M).2+grid.2+(pack (natWordQ grid.1)).2+
      ((List.finRange a).map (fun i=>(storedPrices desk w i len amp longer).2+2)).sum≤_
    change C.2+bound.2+power.2+(qNat M).2+grid.2+(pack (natWordQ grid.1)).2≤Q at constCost
    omega
  · change (terminalCrowded wt share lim.1).2+lim.2+C.2≤_
    change lim.2+C.2≤Q at limCost
    omega

#print axioms scriptGuard_work
end KiwiLean.R412.BitWork
