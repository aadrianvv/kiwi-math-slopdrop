import KiwiLean.R412.SearchCircuitOps

/-! A chart sum of an arbitrary number of valid rational terms has linear,
not iterated-exponential, intermediate bit width. Prove this directly for
each tail and charge each normalization on the actual stored words. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
def sumWire : List Fraction→Fraction×ℕ
  | []=>(zeroTape,2)
  | a::r=>let b:=sumWire r;let z:=addQ a b.1;(z.1,b.2+z.2+3)

theorem sumWire_read (l : List Fraction) (h : ∀z∈l,z.valid) :
    CertifiedTape (sumWire l).1 ∧ (sumWire l).1.read=(l.map Fraction.read).sum := by
  induction l with
  | nil=>exact ⟨certified_bits 0,zeroTape_ok.1⟩
  | cons a r ih=>
    have H:=ih (fun z hz=>h z (List.mem_cons_of_mem _ hz))
    refine ⟨certified_plus ..,?_⟩
    change (addQ a (sumWire r).1).1.read=a.read+(r.map Fraction.read).sum
    rw [addQ_read (h a List.mem_cons_self) H.1.1,H.2]

theorem sumRational_window (l : List ℚ) (w : ℕ) (H : ∀z∈l,Short w z) :
    l.sum.den≤2^(l.length*w) ∧ |l.sum|≤(l.length:ℚ)*2^w := by
  induction l with
  | nil=>simp
  | cons a l ih=>
    have h:=ih (fun z hz=>H z (List.mem_cons_of_mem _ hz));have A:=H a List.mem_cons_self
    simp only [List.sum_cons,List.length_cons,pow_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    constructor
    · have r:=(Nat.le_of_dvd (Nat.mul_pos a.den_pos l.sum.den_pos) (Rat.add_den_dvd a l.sum)).trans
        (Nat.mul_le_mul A.1 h.1)
      simpa only [Nat.mul_comm (2^w)] using r
    have r:=(abs_add_le a l.sum).trans (add_le_add A.bound h.2);linarith

def sumCap (L w : ℕ) := L*(w+1)+(L+w+1)+1

theorem sumWire_width (l : List Fraction) (L w : ℕ) (hl : l.length≤L) (W : ∀z∈l,z.valid ∧ z.width≤w) :
    (sumWire l).1.width≤sumCap L w := by
  have E:=sumWire_read l (fun z hz=>(W z hz).1)
  have H:=sumRational_window (l.map Fraction.read) (w+1) (by
    intro z hz;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz;exact raw_short _ (W a ha).2)
  simp only [List.length_map] at H
  apply E.1.2;rw [E.2]
  apply Short.within;apply Short.combine (b:=L*(w+1)) (c:=L+w+1)
  · exact H.1.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hl))
  have C : l.length≤2^L := hl.trans (Nat.lt_two_pow_self (n:=L)).le
  rw [show L+w+1=L+(w+1) by omega,pow_add]
  exact H.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast C) (by positivity))

theorem sumWire_fee (l : List Fraction) (L w : ℕ) (hl : l.length≤L) (W : ∀z∈l,z.valid ∧ z.width≤w) :
    (sumWire l).2≤2+l.length*(qUnit (sumCap L w)+3) := by
  induction l with
  | nil=>simp [sumWire]
  | cons a l ih=>
    have t : l.length≤L := (Nat.le_succ l.length).trans hl
    have Q (z) (hz : z∈l) := W z (List.mem_cons_of_mem _ hz)
    have V:=ih t Q
    have z:=(W a List.mem_cons_self).2
    have B : w≤sumCap L w := by unfold sumCap;omega
    have C:=addQ_work a _ (z.trans B) (sumWire_width l L w t Q)
    change (sumWire l).2+(addQ a (sumWire l).1).2+3≤2+(l.length+1)*(qUnit (sumCap L w)+3)
    rw [Nat.succ_mul];omega

def sumValues {α : Type} (f : α→Fraction×ℕ) (l : List α) :=
  let v:=gather f l;let z:=sumWire v.1;(z.1,v.2+z.2+3)

theorem sumValues_spec {α : Type} (f : α→Fraction×ℕ) (l : List α)
    (w k : ℕ) (H : ∀i∈l,(f i).1.valid ∧ (f i).1.width≤w ∧ (f i).2≤k) :
    (sumValues f l).1.read=(l.map (fun i=>(f i).1.read)).sum ∧
    (sumValues f l).1.width≤sumCap l.length w ∧
    (sumValues f l).2≤(1+l.length*(k+3))+(2+l.length*(qUnit (sumCap l.length w)+3))+3 := by
  let v:=gather f l
  have Q (z) (hz : z∈v.1) : z.valid ∧ z.width≤w := by
    rw [show v.1=l.map (fun i=>(f i).1) from gather_rows ..,List.mem_map] at hz
    obtain ⟨i,hi,rfl⟩:=hz;exact ⟨(H i hi).1,(H i hi).2.1⟩
  have L : v.1.length=l.length := by simp [v,gather_rows]
  have C:=sumWire_fee v.1 l.length w L.le Q;rw [L] at C
  have F:=gather_cost f l k (fun i hi=>(H i hi).2.2)
  refine ⟨?_,sumWire_width v.1 l.length w L.le Q,Nat.add_le_add_right (Nat.add_le_add F C) 3⟩
  change (sumWire v.1).1.read=_
  rw [(sumWire_read _ (fun z hz=>(Q z hz).1)).2,gather_rows,List.map_map];rfl

#print axioms sumWire_width
#print axioms sumWire_fee
#print axioms sumValues_spec
end KiwiLean.R412.BitWork
