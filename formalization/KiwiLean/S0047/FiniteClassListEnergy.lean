import KiwiLean.S0047.PrefixPairDataCore
/-! Repeated fixed points are determined by degree. Thus maps from sorted
partition rows to reduced class types are injective, and the full spectral
norm is one ordered list sum, without rebuilding a quadratic finset. -/
namespace KiwiLean.S0047
open Finset
noncomputable section

theorem quickFullRows_cut (n:ℕ) (v:List ℕ) (hv:validRows v n n):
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

theorem quickCut_nodup (n:ℕ):((quickPartitionRows n n).map rowCutType).Nodup:=by
  rw [quickPartitionRows_eq]
  apply List.Nodup.map_on _ (partitionRows_nodup _ _)
  intro x hx y hy e
  have C:=congrArg (quickFullRows n) e
  simpa only [quickFullRows_cut n x ((mem_partitionRows _ _ _).mp hx),quickFullRows_cut n y ((mem_partitionRows _ _ _).mp hy)] using C

def finiteEnergyTerm (n:ℕ) (X:Multiset ℕ→ℤ) (p:Bool) (v:List ℕ):ℤ:=
  (classSize n (rowCutType v):ℤ)*(twiceSignedRow p X (rowCutType v))^2

theorem class_energy_ordered (n:ℕ) (X:Multiset ℕ→ℤ) (p:Bool):
    energy (quickClassCatalogue n) (classSize n) (twiceSignedRow p X)=
      ((quickPartitionRows n n).map (finiteEnergyTerm n X p)).sum:=by
  unfold energy quickClassCatalogue
  rw [List.sum_toFinset _ (quickCut_nodup n),List.map_map]
  rfl
#print axioms class_energy_ordered
end
end KiwiLean.S0047
