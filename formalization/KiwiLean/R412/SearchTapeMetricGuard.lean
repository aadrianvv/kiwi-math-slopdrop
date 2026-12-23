import KiwiLean.R412.SearchTapeFiniteTests
import KiwiLean.R412.SearchFractionCompareCost
import KiwiLean.R412.GuardLayer

/-! The malformed-table preflight is a cubic enumeration on actual vertex
addresses. Its triangle predicate performs a normalized rational addition
and a real signed comparison, not a unit-time ordered-field test. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Shifts.Exact
variable {X J : Type}

def compareFee (w : ℕ) := qUnit w+5*(3*w+2)+7

def equalStored (a b : Fraction) :=
  let u:=leQ a b; let v:=leQ b a
  (u.1&&v.1,u.2+v.2+3)

theorem equalStored_true {a b : Fraction} (av:a.valid) (bv:b.valid) :
    (equalStored a b).1=true ↔ a.read=b.read := by
  change ((leQ a b).1 && (leQ b a).1)=true ↔ _
  rw [Bool.and_eq_true,leQ_read av bv,leQ_read bv av];exact le_antisymm_iff.symm

theorem equalStored_cost {a b : Fraction} {w : ℕ} (aW:a.width≤w) (bW:b.width≤w) :
    (equalStored a b).2≤2*compareFee w+3 := by
  have E:=(leQ_work a b aW bW); have F:=(leQ_work b a bW aW)
  change _+_+3≤_; unfold compareFee; omega

def diagRead (f : X→X→Fraction×ℕ) (x : X) :=
  let u:=f x x; let v:=equalStored u.1 (bitsOf 0)
  (v.1,u.2+v.2+2)
def symRead (f : X→X→Fraction×ℕ) (x y : X) :=
  let p:=f x y; let q:=f y x; let e:=equalStored p.1 q.1
  (e.1,p.2+q.2+e.2+3)
def triRead (f : X→X→Fraction×ℕ) (x y z : X) :=
  let p:=f x y; let q:=f y z; let r:=f x z
  let s:=addQ p.1 q.1; let v:=leQ r.1 s.1
  (v.1,p.2+q.2+r.2+s.2+v.2+5)

def metricWords (xs : List X) (f : X→X→Fraction×ℕ) :=
  let v:=everyQ (diagRead f) xs; let s:=everyQ (fun x=>everyQ (symRead f x) xs) xs
  let t:=everyQ (fun x=>everyQ (fun y=>everyQ (triRead f x y) xs) xs) xs
  (v.1&&s.1&&t.1,v.2+s.2+t.2+4)

theorem metricWords_true [Fintype X] (xs : List X) (cover : ∀x,x∈xs) (f : X→X→Fraction×ℕ)
    (d : X→X→ℚ) (ok:∀x y,(f x y).1.valid) (rd:∀x y,(f x y).1.read=d x y) :
    (metricWords xs f).1=metricOK d := by
  have D (x:X) : (diagRead f x).1=true ↔ d x x=0 := by
    change (equalStored _ _).1=true ↔ _
    rw [equalStored_true (ok x x) (bitsOf_valid 0),rd,bitsOf_read]
  have S (x y:X) : (symRead f x y).1=true ↔ d x y=d y x := by
    change (equalStored _ _).1=true ↔ _
    rw [equalStored_true (ok x y) (ok y x),rd,rd]
  have T (x y z:X) : (triRead f x y z).1=true ↔ d x z≤d x y+d y z := by
    change (leQ _ _).1=true ↔ _
    rw [leQ_read (ok x z) (addQ_valid ..),addQ_read (ok x y) (ok y z),rd,rd,rd]
  apply Bool.eq_iff_iff.mpr
  simp only [metricWords,metricOK,decide_eq_true_iff,Bool.and_eq_true,everyQ_true,cover,forall_const,D,S,T,and_assoc]

def mLoop (n k : ℕ) := 1+n*(k+3)
def metricBill (n k w : ℕ) :=
  mLoop n (k+2*compareFee w+5)+mLoop n (mLoop n (2*k+2*compareFee w+6))+
    mLoop n (mLoop n (mLoop n (3*k+qUnit w+compareFee (3*w+2)+5)))+4

theorem metricWords_cost (xs : List X) (f : X→X→Fraction×ℕ)
    (k w : ℕ) (hw : 1≤w) (hc:∀x y,(f x y).2≤k) (ww:∀x y,(f x y).1.width≤w) :
    (metricWords xs f).2≤metricBill xs.length k w := by
  have loop (p : X→Bool×ℕ) (K:ℕ) (h:∀x,(p x).2≤K) :
      (everyQ p xs).2≤mLoop xs.length K := (finiteQ_charge _ _ _ (fun x _=>h x)).1
  have D (x:X) : (diagRead f x).2≤k+2*compareFee w+5 := by
    have H:=hc x x; have U:=equalStored_cost (ww x x) (show (bitsOf 0).width≤w from (show (bitsOf 0).width≤1 by decide).trans hw)
    change _+_+2≤_; omega
  have S (x y:X) : (symRead f x y).2≤2*k+2*compareFee w+6 := by
    have H:=hc x y;have K:=hc y x;have C:=equalStored_cost (ww x y) (ww y x);change _+_+_+3≤_;omega
  have T (x y z:X) : (triRead f x y z).2≤3*k+qUnit w+compareFee (3*w+2)+5 := by
    have H:=hc x y;have K:=hc y z;have P:=hc x z
    have S:=addQ_work _ _ (ww x y) (ww y z)
    have W:=raw_sum_width (ww x y) (ww y z)
    have V:=leQ_work (f x z).1 _ ((ww x z).trans (show w≤3*w+2 by omega)) W
    change _+_+_+_+_+5≤_; unfold compareFee;omega
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (loop _ _ D) (loop _ _ (fun x=>loop _ _ (S x))))
    (loop _ _ (fun x=>loop _ _ (fun y=>loop _ _ (T x y))))) 4

def layerMetricChecks (previous profile : Bool×ℕ) (path : J→Bool×ℕ) (keys : List J) :=
  let r:=everyQ path keys
  (previous.1&&profile.1&&r.1,previous.2+profile.2+r.2+4)

theorem layerMetricChecks_read [Fintype X] [Fintype J] (Q : Bump.Exact.Layer X J)
    (p s : Bool×ℕ) (t : J→Bool×ℕ) (keys: List J) (all:∀j,j∈keys)
    (hp:p.1=metricOK Q.previous) (hs:s.1=metricOK Q.profile) (ht:∀j,(t j).1=metricOK (Q.path j)) :
    (layerMetricChecks p s t keys).1=Q.validQ := by
  apply Bool.eq_iff_iff.mpr
  simp only [layerMetricChecks,Bump.Exact.Layer.validQ,decide_eq_true_iff,Bool.and_eq_true,everyQ_true,
    hp,hs,ht,all,forall_const,and_assoc]

#print axioms metricWords_true
#print axioms metricWords_cost
#print axioms layerMetricChecks_read
end KiwiLean.R412.BitWork
