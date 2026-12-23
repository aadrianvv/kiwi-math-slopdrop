import KiwiLean.R412.SearchTapeMetricGuard
import KiwiLean.R412.SearchFinsetWire
import KiwiLean.R412.Marking

/-! A threshold marking may assign the same numerical breakpoint to several
labels, even in different unreduced tapes. Deduplicate by exact rational
equality, not by comparing representations, before summing retained cells. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Threshold

structure MarkRecord where
  lo : Fraction
  hi : Fraction
  mass : Fraction

def MarkRecord.ok (p : MarkRecord) := p.lo.valid ∧ p.hi.valid ∧ p.mass.valid
def MarkRecord.fits (p : MarkRecord) (w : ℕ) := p.lo.width≤w ∧ p.hi.width≤w ∧ p.mass.width≤w

def endpoints : List MarkRecord→List Fraction×ℕ
  | []=>([],1)
  | a::r=>let t:=endpoints r;(a.lo::a.hi::t.1,t.2+4)

theorem endpoints_spec (l : List MarkRecord) : (endpoints l).1=l.flatMap (fun p=>[p.lo,p.hi]) ∧
    (endpoints l).1.length=2*l.length ∧ (endpoints l).2=1+4*l.length := by
  induction l with | nil=>simp [endpoints] | cons a r ih=>simp [endpoints,ih.1,ih.2,Nat.mul_add];omega

def betweenQ (a b x : Fraction) :=
  let v:=leQ a x;let z:=leQ x b
  (v.1&&z.1,v.2+z.2+3)

def filterWire {α : Type} (f : α→Bool×ℕ) : List α→List α×ℕ
  | []=>([],1)
  | a::r=>let v:=f a;let z:=filterWire f r
          (if v.1 then a::z.1 else z.1,v.2+z.2+3)

theorem filterWire_eq {α : Type} (f : α→Bool×ℕ) (l : List α) :
    (filterWire f l).1=l.filter (fun a=>(f a).1) := by
  induction l with
  | nil=>rfl
  | cons a r ih=>rw [filterWire,List.filter_cons];dsimp only;rw [ih]

theorem filterWire_fee {α : Type} (f : α→Bool×ℕ) (l : List α) (K:ℕ)
    (F:∀a∈l,(f a).2≤K) : (filterWire f l).2≤1+l.length*(K+3) := by
  induction l with
  | nil=>simp [filterWire]
  | cons a r ih=>
    have H:=F a List.mem_cons_self;have T:=ih (fun u hu=>F u (List.mem_cons_of_mem _ hu))
    change (f a).2+(filterWire f r).2+3≤1+(r.length+1)*(K+3);rw [Nat.succ_mul];omega

def uniqueQ : List Fraction→List Fraction×ℕ
  | []=>([],1)
  | a::r=>let z:=uniqueQ r;let b:=anyQ (equalStored a) z.1
          (if b.1 then z.1 else a::z.1,z.2+b.2+3)

theorem uniqueQ_subset (l : List Fraction) : ∀u∈(uniqueQ l).1,u∈l := by
  induction l with
  | nil=>simp [uniqueQ]
  | cons a r ih=>
    intro u hu;rw [uniqueQ] at hu;dsimp only at hu
    split at hu
    · exact List.mem_cons_of_mem _ (ih _ hu)
    rcases List.mem_cons.mp hu with e|e
    · exact List.mem_cons.mpr (.inl e)
    exact List.mem_cons_of_mem _ (ih _ e)

theorem uniqueQ_length (l : List Fraction) : (uniqueQ l).1.length≤l.length := by
  induction l with
  | nil=>rfl
  | cons a r ih=>
    rw [uniqueQ];dsimp only;split
    · exact ih.trans (Nat.le_succ _)
    exact Nat.succ_le_succ ih

theorem uniqueQ_reads (l : List Fraction) (O : ∀u∈l,u.valid) :
    ((uniqueQ l).1.map Fraction.read).Nodup ∧ ∀q,q∈(uniqueQ l).1.map Fraction.read ↔ q∈l.map Fraction.read := by
  induction l with
  | nil=>simp [uniqueQ]
  | cons a r ih=>
    have V (u) (hu:u∈r) := O u (List.mem_cons_of_mem _ hu)
    let z:=uniqueQ r;let t:=anyQ (equalStored a) z.1
    have H:=ih V
    have B : t.1=true ↔ a.read∈z.1.map Fraction.read := by
      rw [show t.1=(anyQ (equalStored a) z.1).1 from rfl,anyQ_true,List.mem_map]
      constructor
      · rintro ⟨x,hx,e⟩
        exact ⟨x,hx,((equalStored_true (O a List.mem_cons_self) (V _ (uniqueQ_subset _ _ hx))).mp e).symm⟩
      rintro ⟨x,hx,e⟩
      exact ⟨x,hx,(equalStored_true (O a List.mem_cons_self) (V _ (uniqueQ_subset _ _ hx))).mpr e.symm⟩
    change (List.map Fraction.read (if t.1 then z.1 else a::z.1)).Nodup ∧ _
    by_cases b:t.1=true
    · rw [ite_eq_left b]; refine ⟨H.1,?_⟩
      intro q;change q∈List.map _ (if t.1 then z.1 else a::z.1) ↔ _
      rw [ite_eq_left b,List.map_cons,List.mem_cons]
      constructor
      · exact fun h=>Or.inr ((H.2 q).mp h)
      intro h;rcases h with e|e
      · exact e ▸ B.mp b
      exact (H.2 q).mpr e
    rw [ite_eq_right b,List.map_cons,List.nodup_cons]
    refine ⟨⟨mt B.mpr b,H.1⟩,?_⟩
    intro q;change q∈List.map _ (if t.1 then z.1 else a::z.1) ↔ _
    rw [ite_eq_right b,List.map_cons,List.map_cons,List.mem_cons,List.mem_cons,H.2]

def uniqueBill (L w : ℕ) := 1+L*((1+L*(2*compareFee w+6))+3)

theorem uniqueQ_fee (l : List Fraction) (L w : ℕ) (len:l.length≤L) (W:∀a∈l,a.width≤w) :
    (uniqueQ l).2≤1+l.length*((1+L*(2*compareFee w+6))+3) := by
  induction l with
  | nil=>simp [uniqueQ]
  | cons a r ih=>
    let z:=uniqueQ r;let f:=equalStored a
    have wh (x) (hx:x∈r):=W x (List.mem_cons_of_mem _ hx)
    have H:=ih ((Nat.le_succ r.length).trans len) wh
    have K:= (finiteQ_charge f z.1 (2*compareFee w+3) (fun u hu=>
      equalStored_cost (W a List.mem_cons_self) (wh u (uniqueQ_subset r _ hu)))).2.1
    have n : z.1.length≤L := (uniqueQ_length _).trans ((Nat.le_succ r.length).trans len)
    have cap : (anyQ f z.1).2≤1+L*(2*compareFee w+6) := K.trans
      (Nat.add_le_add_left (Nat.mul_le_mul n (by omega)) 1)
    change (uniqueQ r).2+(anyQ f z.1).2+3≤1+(r.length+1)*((1+L*(2*compareFee w+6))+3)
    rw [Nat.succ_mul];omega

def markGrid (a b : Fraction) (l : List MarkRecord) :=
  let e:=endpoints l;let f:=filterWire (betweenQ a b) e.1;let u:=uniqueQ (b::f.1)
  (u.1,e.2+f.2+u.2+4)

#print axioms uniqueQ_reads
#print axioms uniqueQ_fee
end KiwiLean.R412.BitWork
