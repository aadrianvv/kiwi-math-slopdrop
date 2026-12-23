import KiwiLean.R412.SearchTapeBreakpoints
import KiwiLean.R412.SearchTapeAddress
import KiwiLean.R412.RationalSites
import Mathlib.Data.Finset.Sort

/-! A physical source-order greedy scan and its fifty-index enlargement.
No choice of an arbitrary good separated set occurs. The implementation
stores the actual surviving finite addresses and reads two real table cells
for each separation test. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Bump.Exact
variable {X : Type} {n : ℕ}

def goOwners {α : Type} (far:α→α→Bool×ℕ) : List α→List α×ℕ
  | []=>([],1)
  | i::r=>let s:=goOwners far r;let b:=everyQ (far i) s.1
          (if b.1 then i::s.1 else s.1,s.2+b.2+3)

theorem goOwners_len {α : Type} (far:α→α→Bool×ℕ) (l:List α) :
    (goOwners far l).1.length≤l.length := by
  induction l with
  | nil=>rfl
  | cons i l h=>rw [goOwners];dsimp only;split <;>simpa only [List.length_cons] using (by first | exact Nat.succ_le_succ h | exact h.trans (Nat.le_succ _) )

theorem goOwners_spec (Q:Strip X n) (ε:ℚ) (far:Fin (n+1)→Fin (n+1)→Bool×ℕ)
    (F:∀i j,(far i j).1=true ↔ ε≤Q.d (Q.site i) (Q.site j)) (l:List (Fin (n+1))) :
    (goOwners far l).1.toFinset=Q.scan ε l := by
  induction l with
  | nil=>rfl
  | cons i l ih=>
    have H:(everyQ (far i) (goOwners far l).1).1=true ↔ ∀j∈Q.scan ε l,ε≤Q.d (Q.site i) (Q.site j) := by
      rw [everyQ_true,←ih];simp [F]
    rw [goOwners,Strip.scan];dsimp only
    by_cases b:(everyQ (far i) (goOwners far l).1).1=true
    · rw [ite_eq_left b,ite_eq_left (H.mp b),List.toFinset_cons,ih]
    rw [ite_eq_right b,ite_eq_right (mt H.mpr b),ih]

theorem goOwners_fee {α : Type} (far:α→α→Bool×ℕ) (l:List α) (L k : ℕ)
    (N:l.length≤L) (F:∀i j,(far i j).2≤k) :
    (goOwners far l).2≤1+l.length*((1+L*(k+3))+3) := by
  induction l with
  | nil=>simp [goOwners]
  | cons a r ih=>
    have len : r.length≤L := (Nat.le_succ _).trans N
    have H:=ih len
    have p:=(finiteQ_charge (far a) (goOwners far r).1 k (fun j _=>F a j)).1
    have t:=p.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((goOwners_len far r).trans len)) 1)
    change (goOwners far r).2+(everyQ (far a) (goOwners far r).1).2+3≤1+(r.length+1)*_
    rw [Nat.succ_mul];omega

def near50 (i j:ℕ) :=
  let v:=subAddr i (j+50);let u:=subAddr j (i+50);let p:=eqAddr v.1 0;let q:=eqAddr u.1 0
  (p.1&&q.1,v.2+u.2+p.2+q.2+106)

theorem near50_read (i j:ℕ) : (near50 i j).1=true ↔ |(i:ℚ)-j|≤50 := by
  change ((eqAddr _ 0).1&&(eqAddr _ 0).1)=true ↔ _
  rw [Bool.and_eq_true,(eqAddr_read ..).1,(eqAddr_read ..).1,(subAddr_read ..).1,(subAddr_read ..).1,
    Nat.sub_eq_zero_iff_le,Nat.sub_eq_zero_iff_le,abs_le]
  have A: i≤j+50 ↔ (i:ℚ)≤j+50 := by exact_mod_cast Iff.rfl
  have B : j ≤ i+50 ↔ (j:ℚ) ≤ i+50 := by exact_mod_cast Iff.rfl
  rw [A,B];constructor <;>rintro ⟨p,q⟩ <;>constructor <;>linarith

theorem near50_work (i j : ℕ) : (near50 i j).2≤2*i+2*j+114 := by
  have A:=(subAddr_read i (j+50)).2;have B:=(subAddr_read j (i+50)).2
  have C:=(eqAddr_read (subAddr i (j+50)).1 0).2;have D:=(eqAddr_read (subAddr j (i+50)).1 0).2
  change _+_+_+_+106≤_;omega

def stripSelections (n : ℕ) (far:Fin (n+1)→Fin (n+1)→Bool×ℕ) :=
  let l:=List.finRange (n+1);let s:=goOwners far l.reverse
  let z:=filterWire (fun (i:Fin (n+1))=>anyQ (fun (j:Fin (n+1))=>near50 i j) (Fin.last n::s.1)) l
  (z.1,(n+2)*(n+3)+2*(n+1)+s.2+z.2+5)

theorem descending_indices (n:ℕ) :
    (Finset.univ:Finset (Fin n)).sort (·≥·)=(List.finRange n).reverse :=
  List.SortedGT.eq_reverse_of_mem_iff_of_sortedLT (by simp) Finset.univ.sortedGT_sort (List.sortedLT_finRange n)

theorem stripSelections_spec (Q:Strip X n) (ε:ℚ) (far:Fin (n+1)→Fin (n+1)→Bool×ℕ)
    (F:∀i j,(far i j).1=true ↔ ε≤Q.d (Q.site i) (Q.site j)) :
    (stripSelections n far).1.Nodup ∧ (stripSelections n far).1.toFinset=Q.chosen ε := by
  let l:=List.finRange (n+1);let s:=(goOwners far l.reverse).1
  have e:s.toFinset=Q.scan ε ((Finset.univ:Finset (Fin (n+1))).sort (·≥·)) := by
    rw [descending_indices];exact goOwners_spec Q ε far F _
  have o:(Fin.last n::s).toFinset=Q.owners ε := by simp [Strip.owners,e]
  let c (i:Fin (n+1)):=anyQ (fun (j:Fin (n+1))=>near50 i j) (Fin.last n::s)
  have f:(stripSelections n far).1=l.filter (fun i=>(c i).1) := filterWire_eq .. 
  rw [f];refine ⟨(List.nodup_finRange _).filter _,?_⟩
  ext i;simp only [List.mem_toFinset,List.mem_filter,Strip.chosen,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [←o];simp [l,c,anyQ_true,near50_read]

def selectionCap (n k : ℕ) :=
  (n+2)*(n+3)+2*(n+1)+(1+(n+1)*((1+(n+1)*(k+3))+3))+
    (1+(n+1)*((1+(n+2)*(4*n+114+3))+3))+5

theorem stripSelections_fee (n k:ℕ) (f:Fin (n+1)→Fin (n+1)→Bool×ℕ) (F:∀i j,(f i j).2≤k) :
    (stripSelections n f).2≤selectionCap n k := by
  let l:=List.finRange (n+1);let s:=goOwners f l.reverse
  have L:l.length=n+1:=List.length_finRange
  have R:l.reverse.length=n+1:=by rw [List.length_reverse,L]
  have S:=goOwners_fee f l.reverse (n+1) k R.le F;rw [R] at S
  have N:(Fin.last n::s.1).length≤n+2 := Nat.succ_le_succ ((goOwners_len f l.reverse).trans R.le)
  let c (i:Fin (n+1)):=anyQ (fun (j:Fin (n+1))=>near50 i j) (Fin.last n::s.1)
  have C (i:Fin (n+1)) : (c i).2≤1+(n+2)*(4*n+114+3) := by
    have h:=(finiteQ_charge (fun (j:Fin (n+1))=>near50 i j) (Fin.last n::s.1) (4*n+114) (fun j _=>
      (near50_work i j).trans (by have a:=i.isLt;have b:=j.isLt;omega))).2.1
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ N) 1)
  have Z:=filterWire_fee c l _ (fun i _=>C i);rw [L] at Z
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left S _) Z) 5

#print axioms stripSelections_spec
#print axioms stripSelections_fee
end KiwiLean.R412.BitWork
