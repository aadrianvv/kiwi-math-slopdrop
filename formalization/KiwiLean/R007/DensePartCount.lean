import KiwiLean.R007.MarkedPartCount
import Mathlib.Data.Nat.Sqrt
/-! Arbitrary small multiplicities in a finite box give an explicit
injective family of ordinary partitions, filling the unmatched area
with ones. The bound is enough against any fixed sparse-support class. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open Finset
def payload {H t:ℕ} (v:Fin H→Fin (t+1)):Multiset ℕ:=
  ∑i,Multiset.replicate (v i).val (i.val+2)
theorem payload_count {H t:ℕ} (v:Fin H→Fin (t+1)) (j:Fin H):
    (payload v).count (j.val+2)=(v j).val:=by
  classical
  unfold payload
  rw [Multiset.count_sum',sum_eq_single j]
  · simp
  · intro b _ q;rw [Multiset.count_replicate, if_neg]
    exact fun h=>q (Fin.ext (by omega))
  · simp

theorem payload_pos {H t:ℕ} (v:Fin H→Fin (t+1)) {a:ℕ} (ha:a∈payload v):0<a:=by
  by_contra neg
  have E:a=0:=by omega
  subst a
  have I:=Multiset.count_pos.mpr ha
  change 0<(∑i:Fin H, Multiset.replicate (v i).val (i.val+2)).count 0 at I
  rw [Multiset.count_sum'] at I
  simp [Multiset.count_replicate] at I

theorem payload_bound {H t:ℕ} (v:Fin H→Fin (t+1)):
    (payload v).sum≤(H*(H+1))*t:=by
  have S:(payload v).sum=∑i:Fin H,(v i).val*(i.val+2):=by
    change Multiset.sumAddMonoidHom (∑i:Fin H,Multiset.replicate (v i).val (i.val+2))=_
    rw [map_sum];simp [Multiset.coe_sumAddMonoidHom,nsmul_eq_mul]
  rw [S]
  calc
    _ ≤∑_i:Fin H,t*(H+1) :=sum_le_sum fun i _=>Nat.mul_le_mul (Nat.le_of_lt_succ (v i).isLt) (by omega)
    _ = _ :=by simp [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]

def box (H n:ℕ) (h:H*(H+1)≤n.sqrt) (v:Fin H→Fin (n.sqrt+1)):Nat.Partition n where
  parts:=payload v+Multiset.replicate (n-(payload v).sum) 1
  parts_pos hi:=by
    rcases Multiset.mem_add.mp hi with a|b
    · exact payload_pos v a
    · have h:=Multiset.eq_of_mem_replicate b;omega
  parts_sum:=by
    have A:=(payload_bound v).trans ((Nat.mul_le_mul_right n.sqrt h).trans (Nat.sqrt_le n))
    simpa [nsmul_eq_mul] using Nat.add_sub_of_le A

theorem box_injective (H n:ℕ) (h:H*(H+1)≤n.sqrt):Function.Injective (box H n h):=by
  intro v w eq;funext i;apply Fin.ext
  have F:=congrArg (fun p:Nat.Partition n=>p.parts.count (i.val+2)) eq
  simpa only [box,Multiset.count_add,payload_count,Multiset.count_replicate,
    if_neg (by omega : (1:ℕ)≠i.val+2),Nat.add_zero] using F

theorem dense_count (H n:ℕ) (h:H*(H+1)≤n.sqrt):
    (n.sqrt+1)^H≤Nat.card (Nat.Partition n):=by
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective _ (box_injective H n h)
#print axioms dense_count
end KiwiLean.R007.PartitionSmooth
