import KiwiLean.R412.SearchBitProduct
import KiwiLean.R412.SearchBitDivision

/-! The integer operations used by a forest price/demand bank on actual
little-endian tapes. Capping output length prevents accumulation of redundant
zero bits during the n² rounds; exact magnitude bounds discharge the cap. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open BitWork

theorem take_word_value (w:ℕ) (a:Word) (h:value a<2^w) : value (a.take w)=value a := by
  induction w generalizing a with
  | zero => change 0=value a; simp only [pow_zero] at h; omega
  | succ w ih =>
    cases a with
    | nil => rfl
    | cons x a =>
      change x.toNat+2*value a<2^(w+1) at h; rw [pow_succ] at h
      change x.toNat+2*value (a.take w)=x.toNat+2*value a
      rw [ih a (by omega)]
def boundedWord (w:ℕ) (u:Word×ℕ) := (u.1.take w,u.2+w+2)
theorem boundedWord_len (w:ℕ) (u:Word×ℕ) : (boundedWord w u).1.length≤w := by
  simp [boundedWord]
def nonzeroBits : Word→Bool×ℕ
  | [] => (false,1)
  | x::a => let q:=nonzeroBits a; (x || q.1,q.2+2)
theorem nonzeroBits_iff (a:Word) : (nonzeroBits a).1=true ↔ 0<value a := by
  induction a with
  | nil => decide
  | cons x a ih => cases x <;> simp [nonzeroBits,value,ih]
theorem nonzeroBits_work (a:Word) : (nonzeroBits a).2=2*a.length+1 := by
  induction a with
  | nil => rfl
  | cons x a ih => simp only [nonzeroBits,ih,List.length_cons]; omega
inductive Arithmetic where | plus | times | divide | minus
def meaning : Arithmetic→ℕ→ℕ→ℕ
  | .plus => (·+·)
  | .times => (·*·)
  | .divide => (·/·)
  | .minus => (·-·)
def evalBinary (w:ℕ) (op:Arithmetic) (a b:Word) : Word×ℕ :=
  boundedWord w (match op with
    | .plus => plus a b
    | .times => times a b
    | .divide =>
      let n:=nonzeroBits b
      if n.1 then let d:=divide b a; (d.1.1,n.2+d.2+2) else ([],n.2+2)
    | .minus =>
      let q:=subtract a b
      (if q.1.2 then [] else q.1.1,q.2+2))
theorem evalBinary_width (w:ℕ) (op:Arithmetic) (a b:Word) : (evalBinary w op a b).1.length≤w :=
  boundedWord_len .. 
theorem evalBinary_value (w:ℕ) (op:Arithmetic) (a b:Word)
    (bound:meaning op (value a) (value b)<2^w) :
    value (evalBinary w op a b).1=meaning op (value a) (value b) := by
  have cap (u:Word×ℕ) (n:ℕ) (hn:n<2^w) (he:value u.1=n) :
      value (boundedWord w u).1=n := (take_word_value w u.1 (he ▸ hn)).trans he
  cases op with
  | plus => exact cap _ _ bound (plus_value a b)
  | times => exact cap _ _ bound (times_value a b)
  | divide =>
    apply cap _ _ bound
    change value (if (nonzeroBits b).1 then ((divide b a).1.1,(nonzeroBits b).2+(divide b a).2+2) else ([],(nonzeroBits b).2+2)).1=value a/value b
    cases e:(nonzeroBits b).1
    · have h:value b=0 := by
        by_contra hb
        have h':=(nonzeroBits_iff b).mpr (Nat.pos_of_ne_zero hb)
        simp [e] at h'
      simp [h,value]
    simpa only [ite_true] using (divide_exact b a ((nonzeroBits_iff b).mp e)).1
  | minus =>
    apply cap _ _ bound
    have H:=subtract_correct a b
    cases e:(subtract a b).1.2
    · simpa only [e,Bool.false_eq_true,ite_false,meaning] using H.2 e
    have h:=(H.1.mp e).le
    simp only [e,ite_true,meaning,value,Nat.sub_eq_zero_of_le h]
theorem evalBinary_work (w:ℕ) (op:Arithmetic) (a b:Word) (ha:a.length≤w) (hb:b.length≤w) :
    (evalBinary w op a b).2≤220*(w+2)^2 := by
  have base:1+w*(100*(w+w+2))+(2*w+3)+w+4≤220*(w+2)^2 := by nlinarith
  have hp:=(plus_size a b).2
  have ht:=(times_size a b).2.trans (Nat.add_le_add_left
    (Nat.mul_le_mul hb (Nat.mul_le_mul_left 100 (by omega : a.length+b.length+2≤w+w+2))) 1)
  have hd:=(divide_work b a).trans (Nat.add_le_add_left
    (Nat.mul_le_mul ha (Nat.mul_le_mul_left 30 (by omega : a.length+b.length+2≤w+w+2))) 1)
  have hs : (subtract a b).2=1+20*(max a.length b.length) := (ripple_size ..).2
  have hm:=max_le ha hb
  have hn:=nonzeroBits_work b
  cases op with
  | plus => change (plus a b).2+w+2≤_; nlinarith [Nat.zero_le (w*w)]
  | times => change (times a b).2+w+2≤_; omega
  | divide =>
    cases e:(nonzeroBits b).1 <;> simp only [evalBinary,boundedWord,e,Bool.false_eq_true,ite_false,ite_true]
    · nlinarith [Nat.zero_le (w*w)]
    nlinarith [Nat.zero_le (w*w)]
  | minus => change (subtract a b).2+2+w+2≤_; nlinarith [Nat.zero_le (w*w)]

/-- Exactly the bank entry m*p/T+1 which sets the number of copies of an arc. -/
def couponBits (w:ℕ) (m p total:Word) : Word×ℕ :=
  let u:=evalBinary w .times m p; let d:=evalBinary w .divide u.1 total
  let r:=evalBinary w .plus d.1 [true]
  (r.1,u.2+d.2+r.2+3)
theorem couponBits_value (w:ℕ) (m p total:Word) (hm:value m*value p<2^w)
    (hq:value m*value p/value total+1<2^w) :
    value (couponBits w m p total).1=value m*value p/value total+1 := by
  let u:=evalBinary w .times m p; let d:=evalBinary w .divide u.1 total
  have hu:value u.1=value m*value p := evalBinary_value w .times m p hm
  have hh:value u.1/value total<2^w := by rw [hu]; omega
  have hd:value d.1=value u.1/value total := evalBinary_value w .divide _ _ hh
  have ht:value d.1+value [true]<2^w := by rw [hd,hu]; exact hq
  exact (evalBinary_value w .plus d.1 [true] ht).trans (by change value d.1+1=_; rw [hd,hu])
theorem couponBits_work (w:ℕ) (m p total:Word) (hw:1≤w) (hm:m.length≤w) (hp:p.length≤w) (ht:total.length≤w) :
    (couponBits w m p total).2≤660*(w+2)^2+3 := by
  let u:=evalBinary w .times m p; let d:=evalBinary w .divide u.1 total
  have a:=evalBinary_work w .times m p hm hp; have b:=evalBinary_work w .divide u.1 total (evalBinary_width ..) ht
  have c:=evalBinary_work w .plus d.1 [true] (evalBinary_width ..) hw
  change u.2≤_ at a; change d.2≤_ at b
  change u.2+d.2+(evalBinary w .plus d.1 [true]).2+3≤_
  omega
#print axioms evalBinary_width
#print axioms evalBinary_value
#print axioms evalBinary_work
#print axioms couponBits_value
#print axioms couponBits_work
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

