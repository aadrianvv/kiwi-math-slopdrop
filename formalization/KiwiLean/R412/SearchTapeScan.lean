import KiwiLean.R412.SearchTapeStateMap
import KiwiLean.R412.SearchTapeRoundDirection
import KiwiLean.R412.SearchTapeRankOne

/-! Integer-addressed, bit-tape feasibility search for the full strict LP.
The caller uses only the Boolean decision; therefore no rank-one return
map needs to be evaluated on the ultimately discarded certificate. Every
rescaled row fed into the next test is nevertheless really constructed. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive Adaptive.Rescale
variable {ι : Type} {m : ℕ}

def tapeScan (eq : ι→ι→Bool×ℕ) (T L : ℕ) (den : Word) :
    ℕ→List (ι×TapeRow m)→Bool×ℕ
  | 0,_ => (false,1)
  | j+1,ls =>
    let rows:=updateTable (normRow L) ls
    let x:=passTape rows.1 T
    let b:=firstRow x.1.1 rows.1
    match b.1 with
    | none => (true,rows.2+x.2+b.2+4)
    | some v =>
      let p:=chosenRow eq x.1.2 rows.1 v
      let w:=roundStored den p.1.2
      let later:=updateTable (contract w.1) ls
      let ans:=tapeScan eq T L den j later.1
      (ans.1,rows.2+x.2+b.2+p.2+w.2+later.2+ans.2+9)

theorem normalized_table (a : ι→Point m) (ls : List (ι×TapeRow m)) (A : AlignedRows a ls) (L : ℕ) :
    AlignedRows (fun i=>normalized L (a i)) (updateTable (normRow L) ls).1 :=
  update_aligned _ _ ls A _ fun p _ h _ =>
    ⟨(normRow_read L p.2).trans (congrArg (normalized L) h),normRow_ok L p.2⟩

theorem contracted_table (a : ι→Point m) (ls : List (ι×TapeRow m)) (A : AlignedRows a ls) (w : TapeRow m) :
    AlignedRows (fun i=>shrink w.point (a i)) (updateTable (contract w) ls).1 :=
  update_aligned _ _ ls A _ fun p _ h hp =>
    ⟨(contract_read w p.2 hp).trans (congrArg (shrink w.point) h),contract_ok w p.2⟩

variable [Fintype ι] [DecidableEq ι]

theorem tapeScan_read (eq : ι→ι→Bool×ℕ) (e : ∀u v,(eq u v).1=true ↔ u=v)
    (L K : ℕ) (den : Word) (hd : value den=grid m K) (j : ℕ)
    (a : ι→Point m) (ls : List (ι×TapeRow m)) (A : AlignedRows a ls) :
    (tapeScan eq (passes (Fintype.card ι) K) L den j ls).1 =
      (scan (ls.map Prod.fst) L K j a).isSome := by
  let T:=passes (Fintype.card ι) K
  induction j generalizing a ls with
  | zero => rfl
  | succ j ih =>
    let nr := updateTable (normRow L) ls
    let b := fun i=>normalized L (a i)
    let o := ls.map Prod.fst
    have N : AlignedRows b nr.1 := normalized_table _ _ A L
    have order : nr.1.map Prod.fst=o := update_names .. 
    let x := passTape nr.1 T
    have X := pass_read b nr.1 N T
    change x.1.1.ok ∧ x.1.1.point=(run b (nr.1.map Prod.fst) T).1 ∧ x.1.2=(run b (nr.1.map Prod.fst) T).2 at X
    rw [order] at X
    let h := firstRow x.1.1 nr.1
    have names : h.1.map Prod.fst=bad b o (run b o T).1 := by
      have hh := firstRow_name b nr.1 N x.1.1; rwa [order,X.2.1] at hh
    cases t : h.1 with
    | none =>
      have B : bad b o (run b o T).1=none := names.symm.trans (by simp [t])
      rw [tapeScan,scan]; change ((match h.1 with | none => _ | some _ => _) : Bool×ℕ).1=_
      rw [t,show bad b o (run b o T).1=none from B]; rfl
    | some v =>
      have B : bad b o (run b o T).1=some v.1 := names.symm.trans (by simp [t])
      let p:=chosenRow eq x.1.2 nr.1 v
      have pick:=chosenRow_spec eq e x.1.2 nr.1 v (firstRow_mem _ _ t)
      change p.1∈nr.1 ∧ p.1.1=pivot (nr.1.map Prod.fst) x.1.2 v.1 at pick
      rw [order,X.2.2] at pick
      let w:=roundStored den p.1.2
      have eh : w.1.point=rounded K (b (pivot o (run b o T).2 v.1)) :=
        (roundStored_read K den hd p.1.2).trans (congrArg (rounded K)
          ((N p.1 pick.1).1.trans (congrArg b pick.2)))
      let zs:=updateTable (contract w.1) ls
      have I := ih (fun i=>shrink w.1.point (a i)) zs.1 (contracted_table a ls A w.1)
      change _=(scan (zs.1.map Prod.fst) L K j _).isSome at I
      rw [show zs.1.map Prod.fst=o from update_names ..,eh] at I
      rw [tapeScan,scan]; change ((match h.1 with | none => _ | some _ => _) : Bool×ℕ).1=_
      rw [t,show bad b o (run b o T).1=some v.1 from B]
      simpa only [Option.isSome_map] using I

#print axioms tapeScan_read
end KiwiLean.R412.BitWork
