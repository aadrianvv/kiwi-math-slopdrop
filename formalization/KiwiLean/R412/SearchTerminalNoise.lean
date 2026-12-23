import KiwiLean.R412.SearchTerminalWall
import KiwiLean.R412.SearchTerminalCutCosts
import KiwiLean.R412.SearchCircuitOps
import KiwiLean.R412.SearchTapePackBound

/-! Measured noise at a local channel from the true global slot words.
The static base-match and same-cell/forbidden membership bits are accessed
on finite tapes. The wall is the actual capped distance, and the slot
integer is read once as a binary rational numerator, never by iterating
through the possible 2^k values. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
namespace KiwiLean.R412.BitWork
open Adaptive
open scoped Classical
variable {n slots : ℕ}

def natWordQ (w : Word) : Fraction := ⟨⟨false,w⟩,[true]⟩
theorem natWordQ_read (w : Word) : (natWordQ w).read=(value w:ℚ) := by
  simp [natWordQ,Fraction.read,Signed.read,Rat.mkRat_eq_div,value]

def termGridRatio (slot grid : Word) : Fraction×ℕ :=
  pack ⟨⟨false,slot⟩,grid⟩

theorem termGridRatio_read (slot grid : Word) : (termGridRatio slot grid).1.read=(value slot:ℚ)/(value grid:ℚ) := by
  rw [termGridRatio,pack_read]
  simp [Fraction.read,Signed.read,Rat.mkRat_eq_div]

theorem termGridRatio_cert (slot grid : Word) : CertifiedTape (termGridRatio slot grid).1 := certified_pack _

def terminalNoiseTerm (d : Fin n→Fraction×ℕ) (fence : Fin slots→Fin n→Bool×ℕ)
    (base : Fin slots→Bool×ℕ) (cap : Fin slots→Fraction×ℕ) (draw : Fin slots→Word×ℕ)
    (grid : Word×ℕ) (i : Fin slots) : Fraction×ℕ :=
  let b:=base i
  let h:=cap i
  let w:=terminalWall d (fence i) h.1
  let j:=draw i
  let r:=termGridRatio j.1 grid.1
  let t:=mulQ r.1 w.1
  (if b.1 then t.1 else zeroTape,b.2+h.2+w.2+j.2+grid.2+r.2+t.2+7)

def terminalNoise (d : Fin n→Fraction×ℕ) (fence : Fin slots→Fin n→Bool×ℕ)
    (base : Fin slots→Bool×ℕ) (cap : Fin slots→Fraction×ℕ) (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) :=
  crowdedSum (terminalNoiseTerm d fence base cap draw grid) (fun _=>(true,1))

/-- Readback is exactly the finite sum of the actual encoded grid fraction
and the actual capped-distance wall on each matching base channel. -/
theorem terminalNoiseTerm_spec (d : Fin n→Fraction×ℕ) (fence : Fin slots→Fin n→Bool×ℕ)
    (base : Fin slots→Bool×ℕ) (cap : Fin slots→Fraction×ℕ) (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (i : Fin slots) (_hd : ∀ x,CertifiedTape (d x).1) (_hc : ∀ i,CertifiedTape (cap i).1) :
    CertifiedTape (terminalNoiseTerm d fence base cap draw grid i).1 ∧
    (terminalNoiseTerm d fence base cap draw grid i).1.read=
      if (base i).1 then (value (draw i).1:ℚ)/(value grid.1:ℚ)*(terminalWall d (fence i) (cap i).1).1.read else 0 := by
  unfold terminalNoiseTerm;dsimp only
  split
  · refine ⟨certified_product ..,?_⟩
    rw [mulQ_read,termGridRatio_read]
  · exact ⟨show CertifiedTape zeroTape from certified_bits 0,zeroTape_ok.1⟩

theorem terminalNoise_read (d : Fin n→Fin n→Fraction×ℕ) (fence : Fin slots→Fin n→Bool×ℕ)
    (base : Fin slots→Bool×ℕ) (cap : Fin slots→Fraction×ℕ) (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (x : Fin n) (hd : ∀ i j,CertifiedTape (d i j).1) (hc : ∀ i,CertifiedTape (cap i).1) :
    CertifiedTape (terminalNoise (d x) fence base cap draw grid).1 ∧
    (terminalNoise (d x) fence base cap draw grid).1.read=
      ∑ i, if (base i).1 then (value (draw i).1:ℚ)/(value grid.1:ℚ)*
        Bump.Exact.wallQ (fun u v=>(d u v).1.read) (Finset.univ.filter fun y=>(fence i y).1=true) (cap i).1.read x else 0 := by
  have H (i : Fin slots):=terminalNoiseTerm_spec (d x) fence base cap draw grid i (hd x) hc
  obtain ⟨cert,E⟩:=crowdedSum_spec (terminalNoiseTerm (d x) fence base cap draw grid) (fun _=>(true,1)) (fun i=>(H i).1)
  refine ⟨cert,E.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_true, (H i).2,terminalWall_read d (fence i) (cap i).1 hd (hc i) x]


def terminalNoiseTermBill (n W K : ℕ) :=
  4*K+(2+n*(2*K+terminalCompareBill W+7))+invBill W+qUnit (W+1)+7

theorem terminalNoiseTerm_work (d : Fin n→Fraction×ℕ) (fence : Fin slots→Fin n→Bool×ℕ)
    (base : Fin slots→Bool×ℕ) (cap : Fin slots→Fraction×ℕ) (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (i : Fin slots) (W K : ℕ)
    (wd : ∀ x,(d x).1.width≤W) (wh : (cap i).1.width≤W)
    (wj : (draw i).1.length≤W) (wg : grid.1.length≤W)
    (cd : ∀ x,(d x).2≤K) (cf : ∀ x,(fence i x).2≤K)
    (cb : (base i).2≤K) (ch : (cap i).2≤K) (cj : (draw i).2≤K) (cg : grid.2≤K) :
    (terminalNoiseTerm d fence base cap draw grid i).1.width≤3*(W+1)+1 ∧
      (terminalNoiseTerm d fence base cap draw grid i).2≤terminalNoiseTermBill n W K := by
  let w:=terminalWall d (fence i) (cap i).1
  let r:=termGridRatio (draw i).1 grid.1
  let p:=mulQ r.1 w.1
  obtain ⟨ww,cw⟩:=terminalWallScan_work d (fence i) (cap i).1 W K wd wh cd cf (List.finRange n)
  change w.1.width≤W at ww
  change w.2≤_ at cw
  rw [List.length_finRange] at cw
  let raw : Fraction:=⟨⟨false,(draw i).1⟩,grid.1⟩
  have R : raw.width≤W := max_le wj wg
  have wr : r.1.width≤W+1 :=(pack_window raw).trans (Nat.add_le_add_right R 1)
  have cr : r.2 ≤ invBill W :=pack_charge raw W R
  have wp := raw_prod_width wr (ww.trans (Nat.le_succ W))
  have cp := mulQ_work r.1 w.1 wr (ww.trans (Nat.le_succ W))
  constructor
  · change (if (base i).1 then p.1 else zeroTape).width≤_
    split
    · exact wp
    · rw [zeroTape_ok.2.2];omega
  · change (base i).2+(cap i).2+w.2+(draw i).2+grid.2+r.2+p.2+7≤_
    change p.2≤_ at cp
    unfold terminalNoiseTermBill;omega

theorem terminalNoise_work (d : Fin n→Fraction×ℕ) (fence : Fin slots→Fin n→Bool×ℕ)
    (base : Fin slots→Bool×ℕ) (cap : Fin slots→Fraction×ℕ) (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (W K : ℕ) (hd : ∀ x,CertifiedTape (d x).1) (hc : ∀ i,CertifiedTape (cap i).1)
    (wd : ∀ x,(d x).1.width≤W) (wh : ∀ i,(cap i).1.width≤W)
    (wj : ∀ i,(draw i).1.length≤W) (wg : grid.1.length≤W)
    (cd : ∀ x,(d x).2≤K) (cf : ∀ i x,(fence i x).2≤K)
    (cb : ∀ i,(base i).2≤K) (ch : ∀ i,(cap i).2≤K) (cj : ∀ i,(draw i).2≤K) (cg : grid.2≤K) :
    (terminalNoise d fence base cap draw grid).1.width≤pathWidth (3*(W+1)+2) slots ∧
      (terminalNoise d fence base cap draw grid).2≤crowdedSumBill slots (3*(W+1)+2) (terminalNoiseTermBill n W K) 1 := by
  let g:=terminalNoiseTerm d fence base cap draw grid
  have cert (i : Fin slots):= (terminalNoiseTerm_spec d fence base cap draw grid i hd hc).1
  have H (i : Fin slots):=terminalNoiseTerm_work d fence base cap draw grid i W K wd (wh i) (wj i) wg cd (cf i) (cb i) (ch i) (cj i) cg
  have hs (i : Fin slots) : Short (3*(W+1)+2) (g i).1.read := by
    simpa only [Nat.add_assoc] using raw_short (g i).1 (H i).1
  exact crowdedSum_work g (fun _=>(true,1)) _ _ 1 cert hs (fun i=>(H i).2) (fun _=>le_rfl)


#print axioms terminalNoise_read
end KiwiLean.R412.BitWork
