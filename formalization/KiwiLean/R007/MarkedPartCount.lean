import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
/-! An elementary, uniform proof of the smoothness of the partition
count. Here we pay for partitions with many different parts but
without a one, by replacing a marked part j with j ones. The image
records j without an auxiliary mark, giving an actual injection. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open Finset
def NoOne {n:ℕ} (p:Nat.Partition n):Prop:=1∉p.parts
def support {n:ℕ} (p:Nat.Partition n):Finset ℕ:=p.parts.toFinset
abbrev Poor (n K:ℕ):={p:Nat.Partition n // (support p).card≤K}
abbrev Rich (n K:ℕ):={p:Nat.Partition n // NoOne p ∧ K≤(support p).card}
abbrev Mark (n:ℕ):=Σp:{p:Nat.Partition n // NoOne p}, ↥(support p.val)
def plant {n:ℕ} (z:Mark n):Nat.Partition n:=by
  let p:=z.1.val;let j:=z.2.val
  have H:j∈p.parts:=Multiset.mem_toFinset.mp z.2.property
  refine ⟨p.parts.erase j+Multiset.replicate j 1,?_,?_⟩
  · intro i hi
    rcases Multiset.mem_add.mp hi with a|b
    · exact p.parts_pos (p.parts.erase_subset j a)
    · have h: i=1:=Multiset.eq_of_mem_replicate b
      omega
  · have S:=congrArg Multiset.sum (Multiset.cons_erase H)
    simpa [p.parts_sum,add_comm] using S

theorem ones_read {n:ℕ} (z:Mark n):(plant z).parts.count 1=z.2.val := by
  let p:=z.1.val;let j:=z.2.val
  have A:1∉p.parts.erase j:=fun h=>z.1.property (p.parts.erase_subset j h)
  change Multiset.count 1 (p.parts.erase j+Multiset.replicate j 1)=j
  simp [Multiset.count_eq_zero.mpr A]

theorem plant_injective (n:ℕ):Function.Injective (@plant n) := by
  rintro ⟨⟨p,hp⟩,⟨i,hi⟩⟩ ⟨⟨q,hq⟩,⟨j,hj⟩⟩ he
  have ij:i=j:= (ones_read (⟨⟨p,hp⟩,⟨i,hi⟩⟩:Mark n)).symm.trans
    ((congrArg (fun x:Nat.Partition n=>x.parts.count 1) he).trans (ones_read (⟨⟨q,hq⟩,⟨j,hj⟩⟩:Mark n)))
  subst j
  have F:=congrArg Nat.Partition.parts he
  change p.parts.erase i+Multiset.replicate i 1=q.parts.erase i+Multiset.replicate i 1 at F
  have G:=add_right_cancel F
  have pq:p=q:=Nat.Partition.ext ((Multiset.cons_erase (Multiset.mem_toFinset.mp hi)).symm.trans
    ((congrArg (fun v:Multiset ℕ=>i ::ₘ v) G).trans (Multiset.cons_erase (Multiset.mem_toFinset.mp hj))))
  subst q;rfl

def markRank {n K:ℕ} (p:Rich n K) (j:Fin K):Mark n:=by
  classical
  let e:= (Fintype.equivFin (↑(support p.val))).symm
  have h:j.val<Fintype.card (↑(support p.val)):=by simpa only [Fintype.card_coe] using (j.isLt.trans_le p.property.2)
  exact ⟨⟨p.val,p.property.1⟩,e ⟨j.val,h⟩⟩
theorem markRank_injective (n K:ℕ):Function.Injective (fun w:Rich n K×Fin K=>markRank w.1 w.2):=by
  rintro ⟨p,i⟩ ⟨q,j⟩ H
  have eq:p=q:=Subtype.ext (congrArg (fun x:Mark n=>x.1.val) H)
  subst q
  have E: (markRank p i).2.val=(markRank p j).2.val:=congrArg (fun m:Mark n=>m.2.val) H
  let e:=(Fintype.equivFin (↑(support p.val))).symm
  let a:Fin (Fintype.card (↑(support p.val))) :=⟨i.val,by simpa using i.isLt.trans_le p.property.2⟩
  let b:Fin (Fintype.card (↑(support p.val))) :=⟨j.val,by simpa using j.isLt.trans_le p.property.2⟩
  have ab:e a=e b:=Subtype.ext E
  have ijv:i.val=j.val:=congrArg (fun q:Fin (Fintype.card (↑(support p.val)))=>q.val) (e.injective ab)
  have ij:i=j:=Fin.ext ijv
  subst j;rfl

theorem rich_weight (n K:ℕ):Nat.card (Rich n K)*K≤Nat.card (Nat.Partition n):=by
  have h:=Nat.card_le_card_of_injective _ ((plant_injective n).comp (markRank_injective n K))
  simpa only [Nat.card_prod,Nat.card_fin] using h

/-- Exactly the ordinary partition count p(n)-p(n-1); no asymptotic
input about p(n) is used. -/
theorem one_split (n:ℕ):Nat.card {p:Nat.Partition (n+1) // NoOne p}+Nat.card (Nat.Partition n)=Nat.card (Nat.Partition (n+1)):=by
  classical
  have E:=Nat.Partition.partitionWithPartEquiv (n:=n+1) (a:=1) (by omega) (by omega)
  have J:Nat.card {p:Nat.Partition (n+1)//1∈p.parts}=Nat.card (Nat.Partition n):=by
    simpa only [Nat.add_sub_cancel] using Nat.card_congr E
  rw [←J,←Nat.card_sum]
  exact Nat.card_congr ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun p:Nat.Partition (n+1)=>1∈p.parts)))

#print axioms plant_injective
#print axioms rich_weight
#print axioms one_split
end KiwiLean.R007.PartitionSmooth
