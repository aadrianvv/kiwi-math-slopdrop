import KiwiLean.R412.SearchForestPriceBits

/-! The demand bank's list machine on bounded binary prices. The copy
multiplicity is never scanned as an exponentially large price: its decoded
value is at most the number of bank cells plus one. The total and input
row count are accumulated as words, not supplied by an oracle. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open BitWork
variable {J:Type}
def sumWords (w:ℕ) (read:J→Word) : List J→Word×ℕ
  | [] => ([],1)
  | j::js => let t:=sumWords w read js; let s:=evalBinary w .plus (read j) t.1; (s.1,t.2+s.2+3)
theorem sumWords_len (w:ℕ) (read:J→Word) (js:List J) : (sumWords w read js).1.length≤w := by
  cases js with
  | nil => exact Nat.zero_le _
  | cons j js => exact evalBinary_width w .plus (read j) (sumWords w read js).1
def sumVal (read:J→Word) (js:List J) := (js.map fun j=>value (read j)).sum
theorem sumWords_val (w:ℕ) (read:J→Word) (js:List J) (h:sumVal read js<2^w) :
    value (sumWords w read js).1=sumVal read js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change value (read j)+sumVal read js<2^w at h
    have H:=ih (show sumVal read js<2^w by omega)
    exact (evalBinary_value w .plus _ _ (by change value (read j)+value (sumWords w read js).1<_; rw [H]; exact h)).trans
      (by change value (read j)+value (sumWords w read js).1=_; rw [H]; rfl)
theorem sumWords_work (w:ℕ) (read:J→Word) (js:List J) (h:∀j∈js,(read j).length≤w) :
    (sumWords w read js).2≤1+js.length*(220*(w+2)^2+3) := by
  induction js with
  | nil => simp [sumWords]
  | cons j js ih =>
    have H:=ih (fun u hu=>h u (List.mem_cons_of_mem _ hu))
    have S:=evalBinary_work w .plus (read j) (sumWords w read js).1 (h _ (List.mem_cons_self)) (sumWords_len ..)
    change (sumWords w read js).2+(evalBinary w .plus (read j) (sumWords w read js).1).2+3≤_
    rw [List.length_cons,Nat.succ_mul]; omega
theorem sumVal_ones (js:List J) : sumVal (fun _=>[true]) js=js.length := by
  induction js with
  | nil => rfl
  | cons j js ih => change 1+sumVal (fun _=>[true]) js=js.length+1; omega
theorem le_sumVal {read:J→Word} {js:List J} {j:J} (hj:j∈js) : value (read j)≤sumVal read js := by
  induction js with
  | nil => simp at hj
  | cons a js ih =>
    change value (read j)≤value (read a)+sumVal read js
    rcases List.mem_cons.mp hj with e|e
    · subst j; omega
    exact (ih e).trans (Nat.le_add_left ..)

def repeatBits (j:J) : Word→List J×ℕ
  | [] => ([],1)
  | d::ds =>
    let t:=repeatBits j ds; let z:=t.1++t.1
    (if d then j::z else z,t.2+2*t.1.length+4)
theorem repeatBits_val (j:J) (q:Word) : (repeatBits j q).1=List.replicate (value q) j := by
  induction q with
  | nil => rfl
  | cons d ds ih =>
    cases d <;> simp only [repeatBits,ih,value,Bool.toNat_false,Bool.toNat_true,
      Bool.false_eq_true,ite_false,ite_true,Nat.zero_add,←List.replicate_add]
    · rw [two_mul]
    rw [two_mul,Nat.one_add,List.replicate_succ]
theorem repeatBits_work (j:J) (q:Word) :
    (repeatBits j q).2≤1+q.length*(2*value q+4) := by
  induction q with
  | nil => simp [repeatBits]
  | cons d ds ih =>
    have V:value ds≤value (d::ds) := by change _≤d.toNat+2*value ds; omega
    have H:=ih.trans (Nat.add_le_add_left (Nat.mul_le_mul_left ds.length (by omega : 2*value ds+4≤2*value (d::ds)+4)) 1)
    change (repeatBits j ds).2+2*(repeatBits j ds).1.length+4≤_
    rw [repeatBits_val,List.length_replicate,List.length_cons,Nat.succ_mul ds.length]; omega
def binaryRows (w:ℕ) (m total:Word) : List (J×Word)→List J×ℕ
  | [] => ([],1)
  | e::ps =>
    let q:=couponBits w m e.2 total; let u:=repeatBits e.1 q.1; let t:=binaryRows w m total ps
    (u.1++t.1,q.2+u.2+t.2+2*u.1.length+4)
def entry (m T:ℕ) (p:J×Word) := m*value p.2/T+1
theorem binaryRows_val (w:ℕ) (m T:Word) (ps:List (J×Word)) (h:∀p∈ps,
    value m*value p.2<2^w ∧ entry (value m) (value T) p<2^w) :
    (binaryRows w m T ps).1=ps.flatMap (fun p=>List.replicate (entry (value m) (value T) p) p.1) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have H:=h p (List.mem_cons_self)
    have hh:=couponBits_value w m p.2 T H.1 H.2
    rw [binaryRows,List.flatMap_cons,repeatBits_val,hh,ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))]; rfl
def entryWork (W L:ℕ) := 660*(W+2)^2+3+(1+W*(2*(L+1)+4))+2*(L+1)+4
theorem binaryRows_work (w L:ℕ) (m T:Word) (ps:List (J×Word)) (hw:1≤w) (hm:m.length≤w) (ht:T.length≤w)
    (h:∀p∈ps,p.2.length≤w ∧ value m*value p.2<2^w ∧ entry (value m) (value T) p<2^w ∧ entry (value m) (value T) p≤L+1) :
    (binaryRows w m T ps).2≤1+ps.length*entryWork w L := by
  induction ps with
  | nil => simp [binaryRows]
  | cons p ps ih =>
    obtain ⟨len,pm,cap,small⟩:=h p (List.mem_cons_self)
    have H:=ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))
    let q:=couponBits w m p.2 T; let u:=repeatBits p.1 q.1
    have qa:=couponBits_work w m p.2 T hw hm len ht
    have qv:value q.1=entry (value m) (value T) p := couponBits_value w m p.2 T pm cap
    have ql:q.1.length≤w := evalBinary_width w .plus (evalBinary w .divide (evalBinary w .times m p.2).1 T).1 [true]
    have hl:u.1.length=value q.1 := by rw [show u.1=List.replicate (value q.1) p.1 from repeatBits_val ..,List.length_replicate]
    have ur: u.2≤1+w*(2*(L+1)+4) := (repeatBits_work ..).trans (Nat.add_le_add_left
      (Nat.mul_le_mul ql (by omega)) 1)
    change q.2≤660*(w+2)^2+3 at qa
    change q.2+u.2+(binaryRows w m T ps).2+2*u.1.length+4≤_
    have pay:q.2+u.2+2*u.1.length+4≤entryWork w L := by unfold entryWork; omega
    rw [List.length_cons,Nat.succ_mul ps.length]; omega

def binaryDemandBank (w:ℕ) (ps:List (J×Word)) :=
  let m:=sumWords w (fun _=>[true]) ps; let t:=sumWords w Prod.snd ps; let u:=binaryRows w m.1 t.1 ps
  (u.1,m.2+t.2+u.2+4)
theorem binaryDemandBank_exact (w:ℕ) (ps:List (J×Word)) (hw:1≤w)
    (hn:ps.length+1<2^w) (hs:sumVal Prod.snd ps<2^w) (hp:∀p∈ps,p.2.length≤w ∧ ps.length*value p.2<2^w) :
    let a:=binaryDemandBank w ps; let n:=ps.length; let T:=sumVal Prod.snd ps
    a.1=ps.flatMap (fun p=>List.replicate (entry n T p) p.1) ∧
    a.2≤(1+n*(220*(w+2)^2+3))+(1+n*(220*(w+2)^2+3))+(1+n*entryWork w n)+4 := by
  let m:=sumWords w (fun _=>[true]) ps; let t:=sumWords w Prod.snd ps
  have mv:value m.1=ps.length := (sumWords_val w _ _ ((sumVal_ones ps) ▸ (by omega : ps.length<2^w))).trans (sumVal_ones ps)
  have tv:value t.1=sumVal Prod.snd ps:=sumWords_val w _ _ hs
  have hm (p:J×Word) (h:p∈ps) : entry (value m.1) (value t.1) p≤ps.length+1 := by
    rw [entry,mv,tv]
    apply Nat.succ_le_succ; apply Nat.div_le_of_le_mul
    simpa only [Nat.mul_comm ps.length] using Nat.mul_le_mul_left ps.length (le_sumVal (read:=Prod.snd) h)
  have H (p:J×Word) (h:p∈ps) : p.2.length≤w ∧ value m.1*value p.2<2^w ∧ entry (value m.1) (value t.1) p<2^w ∧
      entry (value m.1) (value t.1) p≤ps.length+1 := by
    refine ⟨(hp p h).1,?_,(hm p h).trans_lt hn,hm p h⟩; rw [mv]; exact (hp p h).2
  have hc:=binaryRows_val _ _ _ _ (fun p hp=>⟨(H p hp).2.1,(H p hp).2.2.1⟩)
  have hwk:=binaryRows_work w ps.length m.1 t.1 ps hw (sumWords_len ..) (sumWords_len ..) H
  have A:=sumWords_work w (fun _:J×Word=>[true]) ps (fun _ _=>hw)
  have B:=sumWords_work w Prod.snd ps (fun p h=>(hp p h).1)
  exact ⟨hc.trans (by rw [mv,tv]),Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add A B) hwk) 4⟩
#print axioms repeatBits_val
#print axioms binaryRows_val
#print axioms binaryDemandBank_exact
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

