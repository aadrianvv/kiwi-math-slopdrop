import KiwiLean.S0047.NarrowDemandRank
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Combinatorics.Young.YoungDiagram

/-! The manuscript's T_k=k*m−choose(k,2), total available area and
true Young-row hook subtraction in the narrow staircase. These are
actual diagram rows, not free vectors with an asserted total. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped BigOperators Classical

theorem prefix_closed {m k:ℕ} (h:k≤m+1):
    demandPrefix m k+k.choose 2=k*m:=by
  induction k with
  | zero=>simp [demandPrefix]
  | succ k ih=>
    have H:=ih (by omega)
    have E:demandPrefix m (k+1)=demandPrefix m k+(m-k):=by simp [demandPrefix,Fin.sum_univ_castSucc]
    rw [E,Nat.choose_succ_succ k 1,Nat.choose_one_right,Nat.succ_mul]
    change demandPrefix m k+(m-k)+(k+k.choose 2)=k*m+m
    have km:k≤m:=by omega
    omega

theorem triangle_area (m:ℕ):demandPrefix m m=m.choose 2+m:=by
  induction m with
  | zero=>simp [demandPrefix]
  | succ m ih=>
    have E:demandPrefix (m+1) (m+1)=(m+1)+demandPrefix m m:=by
      simp only [demandPrefix,Fin.sum_univ_succ,Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub]
    rw [E,ih,Nat.choose_succ_succ m 1,Nat.choose_one_right]
    change m+1+(m.choose 2+m)=m+m.choose 2+(m+1)
    omega

theorem concat_demand (m j k:ℕ):
    (∑i:Fin j,(m-i.val))+(∑i:Fin k,(m-(j+i.val)))=demandPrefix m (j+k):=by
  unfold demandPrefix
  rw [←Equiv.sum_comp finSumFinEquiv (fun i:Fin (j+k)=>m-i.val),Fintype.sum_sum_type]
  simp only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,Fin.val_castAdd,Fin.val_natAdd]

theorem total_rows (μ:YoungDiagram):(∑i:Fin (μ.colLen 0),μ.rowLen i.val)=μ.card:=by
  rw [←List.sum_ofFn,←μ.sum_rowLens_eq_card]
  congr 1;apply List.ext_getElem
  · simp
  · simp

def hookRemoved (μ:YoungDiagram) (j:ℕ) (i:Fin (μ.colLen 0)):ℕ:=
  if i.val=0 then j else if i.val<j.choose 2+1 then 1 else 0
def residualHeight (μ:YoungDiagram) (j:ℕ) (i:Fin (μ.colLen 0)):ℕ:= μ.rowLen i.val-hookRemoved μ j i

theorem hook_cost (μ:YoungDiagram) {j:ℕ} (jp:0<j) (height:j.choose 2+1≤μ.colLen 0):
    (∑i,hookRemoved μ j i)=j+j.choose 2:=by
  let root:Fin (μ.colLen 0):=⟨0,by omega⟩
  have E(i:Fin (μ.colLen 0)):hookRemoved μ j i =
      (if i=root then j-1 else 0)+(if i.val<j.choose 2+1 then 1 else 0):=by
    by_cases h:i=root
    · subst i;simp [hookRemoved,root];omega
    · have h0:i.val≠0:=fun v=>h (Fin.ext v)
      simp [hookRemoved,h,h0]
  have N:(∑i:Fin (μ.colLen 0),if i.val<j.choose 2+1 then 1 else 0)=j.choose 2+1:=by
    rw [←Finset.card_filter,←Fintype.card_ofFinset]
    exact Fintype.card_fin_lt_of_le height
  simp_rw [E];rw [sum_add_distrib,N];simp;omega

theorem residual_area (μ:YoungDiagram) {j:ℕ} (jp:0<j) (width:j≤μ.rowLen 0) (height:j.choose 2+1≤μ.colLen 0):
    (∑i,residualHeight μ j i)+(j+j.choose 2)=μ.card:=by
  have cap(i:Fin (μ.colLen 0)):hookRemoved μ j i≤μ.rowLen i:=by
    by_cases h:i.val=0
    · simpa only [hookRemoved,h,ite_true] using width
    · have present:(i.val,0)∈μ:=YoungDiagram.mem_iff_lt_colLen.mpr i.isLt
      have positive:=YoungDiagram.mem_iff_lt_rowLen.mp present
      simp only [hookRemoved,h,ite_false];split <;> omega
  rw [←hook_cost μ jp height,←sum_add_distrib,←total_rows]
  exact sum_congr rfl (fun i _=>Nat.sub_add_cancel (cap i))

#print axioms prefix_closed
#print axioms residual_area
end
end KiwiLean.S0047.NarrowGate
