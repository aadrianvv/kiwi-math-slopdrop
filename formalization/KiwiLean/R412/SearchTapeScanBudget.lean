import KiwiLean.R412.SearchTapeScan
import KiwiLean.R412.SearchTapePassBudget
import KiwiLean.R412.SearchTapeNormBudget

/-! A complete polynomial bit toll for an unconditionally terminating
strict LP decision. The budget includes normalization, all tested rows,
the frequency table, rank-one grid rounding, and every new coefficient
of every recursive rescaling state. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Finset Adaptive Adaptive.Rescale
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

def gridRoundBill (m b : ℕ) := 1+m*(2*m+roundBudget b+7)+(m+1)*(m+2)+3

def scanBill (m R B L K T E : ℕ) :=
  let nr:=1+R*(normBill m B L+5)
  let run:=startPass m+T*passBill m R B T
  let check:=1+R*(probeCost m (passWidth m B T)+4)
  let pivot:=pivotBill R T E+3
  let round:=gridRoundBill m (B+grid m K+3)
  let shrink:=1+R*(contractBill m (mixedWidth m B (grid m K) 0 2)+5)
  nr+run+check+pivot+round+shrink+9

theorem tapeScan_cost (eq : ι→ι→Bool×ℕ) (e : ∀u v,(eq u v).1=true ↔ u=v)
    (E : ℕ) (eqCost : ∀i j,(eq i j).2≤E) (L K : ℕ) (hK : 0<K)
    (den : Word) (hd : value den=grid m K) (hw : den.length≤grid m K+1)
    (cap j B : ℕ) (reserve : B+j*stepDen m K≤cap) (a : ι→Point m) (H : Ready a B)
    (ls : List (ι×TapeRow m)) (A : AlignedRows a ls) :
    let T:=passes (Fintype.card ι) K
    (tapeScan eq T L den j ls).2≤1+j*scanBill m ls.length cap L K T E := by
  intro T
  induction j generalizing a B ls with
  | zero => simp [tapeScan]
  | succ j ih =>
    let nr := updateTable (normRow L) ls
    let b := fun i=>normalized L (a i)
    let o := ls.map Prod.fst
    have H' : Ready a cap := H.mono (by omega)
    have N : AlignedRows b nr.1 := normalized_table _ _ A L
    have len : nr.1.length=ls.length := update_len ..
    have nrC : nr.2≤1+ls.length*(normBill m cap L+5) :=
      update_bill _ _ _ (fun p hp=>ready_normalization H' p.1 p.2 (A p hp).1 (A p hp).2 L)
    let x := passTape nr.1 T
    have X := pass_read b nr.1 N T
    change x.1.1.ok ∧ x.1.1.point=(run b (nr.1.map Prod.fst) T).1 ∧ x.1.2=(run b (nr.1.map Prod.fst) T).2 at X
    have pc : x.2≤startPass m+T*passBill m ls.length cap T := by
      simpa only [len] using encoded_pass_work (L:=L) H' nr.1 N T (le_refl T)
    let test:=firstRow x.1.1 nr.1
    have tc : test.2≤1+ls.length*(probeCost m (passWidth m cap T)+4) := by
      rw [←len]
      apply firstRow_cost; intro p hp
      have hh := prefix_limits (L:=L) H' (nr.1.map Prod.fst) (le_refl T) x.1.1 p.2 p.1
        X.2.1 (N p hp).1 X.1 (N p hp).2
      exact badTest_work _ _ _ (by unfold passWidth; omega) hh.1 hh.2
    rw [tapeScan,Nat.succ_mul]
    cases t : test.1 with
    | none =>
      change nr.2+x.2+test.2+4≤_
      dsimp only [scanBill]; omega
    | some v =>
      let p:=chosenRow eq x.1.2 nr.1 v
      obtain ⟨pick,_⟩:=chosenRow_spec eq e x.1.2 nr.1 v (firstRow_mem _ _ t)
      change p.1∈nr.1 at pick
      have hl : x.1.2.length≤T := X.2.2 ▸ (run_length b (nr.1.map Prod.fst) T).1
      have pi : p.2≤pivotBill ls.length T E+3 := by
        apply Nat.add_le_add_right ((topRow_work eq E eqCost x.1.2 nr.1).trans ?_)
        rw [len]; unfold pivotBill; gcongr
      let w:=roundStored den p.1.2
      have wr : w.1.point=rounded K (b p.1.1) :=
        (roundStored_read K den hd p.1.2).trans (congrArg (rounded K) (N p.1 pick).1)
      obtain ⟨d,pos,lim,dg⟩:=H'.fixed
      have R : w.2≤gridRoundBill m (cap+grid m K+3) := by
        apply roundStored_work _ _ _ (by omega) (by omega)
        intro k; apply ((N p.1 pick).2 k).2
        change Within _ (p.1.2.point k); rw [(N p.1 pick).1]
        exact ((((dg p.1.1).normal L).short pos lim (doubling_size_eq (H'.bound _) (L+1)) k).mono
          (by omega)).within
      let zs:=updateTable (contract w.1) ls
      have slim : size w.1.point≤((2:ℚ)^2)^2 := by
        rw [wr]; exact (round_small hK (normal_upper (H'.bound _) L)).trans (by norm_num)
      have sg : Fixed (grid m K) w.1.point := wr ▸ rounded_grid hK _
      have sc : zs.2≤1+ls.length*(contractBill m (mixedWidth m cap (grid m K) 0 2)+5) := by
        apply update_bill; intro u hu
        have aa:=A u hu
        apply arrays_contract w.1 u.2 aa.2 (roundStored_ok den p.1.2) pos (grid_pos _ hK) lim Nat.lt_two_pow_self.le
        · exact aa.1 ▸ dg u.1
        · exact sg
        · simpa only [aa.1,pow_zero,one_pow] using H'.bound u.1
        · exact slim
      have reserve' : (B+stepDen m K)+j*stepDen m K≤cap := by rw [Nat.succ_mul] at reserve; omega
      have ready : Ready (fun i=>shrink w.1.point (a i)) (B+stepDen m K) := by rw [wr]; exact H.step hK L p.1.1
      have I := ih _ reserve' _ ready zs.1 (contracted_table a ls A w.1)
      rw [show zs.1.length=ls.length from update_len ..] at I
      change nr.2+x.2+test.2+p.2+w.2+zs.2+(tapeScan eq T L den j zs.1).2+9≤_
      dsimp only [scanBill] at I ⊢
      omega

#print axioms tapeScan_cost
end KiwiLean.R412.BitWork
