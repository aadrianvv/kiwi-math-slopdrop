import KiwiLean.S0047.FiniteTenPairing
import KiwiLean.S0047.SmallHookLift
/-! Classwise exact finite check for the degree-twelve rectangle repair.
Avoid building the whole slowly reducing multiplicity numeral in one expression. -/
namespace KiwiLean.S0047.Rect12Cert
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

open Finset
private theorem reconstruct (n:ℕ) (v:List ℕ) (hv:validRows v n n):
    quickFullRows n (rowCutType v)=v:=by
  let u:=rowCutType v
  let r:Multiset ℕ:=(v:Multiset ℕ).filter (fun x=>¬2≤x)
  have he:u+r=(v:Multiset ℕ):=Multiset.filter_add_not _ _
  have E:r=Multiset.replicate r.card 1:=by
    apply Multiset.eq_replicate_card.mpr
    intro x hx
    have H:=Multiset.mem_filter.mp hx
    have P:0<x:=(hv.2.2 x H.1).1
    omega
  have mass:u.sum+r.card=n:=by
    have S:=congrArg Multiset.sum he
    rw [Multiset.sum_add] at S
    have S':r.sum=r.card:=by conv_lhs=>rw [E];simp
    rw [S'] at S
    exact S.trans hv.1
  have F:u+Multiset.replicate (n-u.sum) 1=(v:Multiset ℕ):=by
    rw [show n-u.sum=r.card by omega,←E];exact he
  rw [quickFullRows_eq,fullCycleRows,F,Multiset.coe_sort]
  exact List.mergeSort_eq_self (· ≥ ·) hv.2.1.pairwise
private theorem no_dupes (n:ℕ):((quickPartitionRows n n).map rowCutType).Nodup:=by
  rw [quickPartitionRows_eq]
  apply List.Nodup.map_on _ (partitionRows_nodup _ _)
  intro x hx y hy e
  have C:=congrArg (quickFullRows n) e
  simpa only [reconstruct n x ((mem_partitionRows _ _ _).mp hx),reconstruct n y ((mem_partitionRows _ _ _).mp hy)] using C
def term (v:List ℕ):ℤ :=
  let u:=rowCutType v
  (classSize 12 u:ℤ) * twiceSignedRow true (fun w=>fastSmallChar 2 [4,4,4] (quickFullRows 12 w)) u *
    fastSmallChar 2 [6,6] (quickFullRows 12 u)
theorem ordered : quickRowNumerator 12 (fastSmallChar 2) [4,4,4] [6,6] true =
    ((quickPartitionRows 12 12).map term).sum:=by
  unfold quickRowNumerator correlation
  rw [List.sum_toFinset _ (no_dupes 12),List.map_map]
  rfl
end
end KiwiLean.S0047.Rect12Cert
