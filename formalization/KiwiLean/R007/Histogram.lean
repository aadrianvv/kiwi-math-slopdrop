import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Tactic
/-! Multiplicities of the actual positive parts 1,...,d, without ordering
or labelling equal-height columns. Their weight is the number of cells. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open Finset
def histogram (d:ℕ) (s:Multiset ℕ) (i:Fin d):ℕ := s.count (i.val+1)
def bag {d:ℕ} (a:Fin d→ℕ):Multiset ℕ := ∑ i,Multiset.replicate (a i) (i.val+1)
def arrayMass {d:ℕ} (a:Fin d→ℕ):ℕ := ∑ i,(i.val+1)*a i
theorem bag_count {d:ℕ} (a:Fin d→ℕ) (k:ℕ):
    (bag a).count k=∑i:Fin d,if i.val+1=k then a i else 0 := by
  simp only [bag,Multiset.count_sum',Multiset.count_replicate]
@[simp] theorem histogram_bag {d:ℕ} (a:Fin d→ℕ) : histogram d (bag a)=a := by
  funext i
  have same (j:Fin d) : j.val=i.val ↔ j=i := Fin.val_injective.eq_iff
  simp [histogram,bag_count,same]
theorem bag_bounds {d k:ℕ} (a:Fin d→ℕ) (hk:k∈bag a): 0<k ∧ k≤d := by
  by_contra hn
  have ne (i:Fin d):i.val+1≠k:=by have hi:=i.isLt; omega
  have z:(bag a).count k=0:=by simp [bag_count,ne]
  exact (Multiset.count_eq_zero.mp z) hk
theorem bag_histogram {d:ℕ} (s:Multiset ℕ) (bound:∀k∈s,0<k ∧ k≤d):
    bag (histogram d s)=s := by
  apply Multiset.ext.mpr
  intro k
  by_cases hk:0<k ∧ k≤d
  · let i:Fin d:=⟨k-1,by omega⟩
    have e:i.val+1=k:=by dsimp [i]; omega
    have eq:=congrFun (histogram_bag (histogram d s)) i
    simpa only [histogram,e] using eq
  · have hs:k∉s:=fun h=>hk (bound k h)
    have hq:k∉bag (histogram d s):=fun h=>hk (bag_bounds _ h)
    rw [Multiset.count_eq_zero.mpr hq,Multiset.count_eq_zero.mpr hs]
@[simp] theorem bag_sum {d:ℕ} (a:Fin d→ℕ):(bag a).sum=arrayMass a := by
  change (Multiset.sumAddMonoidHom:Multiset ℕ→+ℕ) (∑ i,Multiset.replicate (a i) (i.val+1))=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Multiset.coe_sumAddMonoidHom,Nat.mul_comm]
#print axioms histogram_bag
#print axioms bag_histogram
#print axioms bag_sum
end KiwiLean.R007
