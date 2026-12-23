import KiwiLean.R412.SearchTapeFields
import KiwiLean.R412.SearchFiniteQSum
import KiwiLean.R412.SearchFinsetWire
import KiwiLean.R412.RationalLimit

/-! The numerical surface of the submitted report, including both signed
pulse terms at each original level, the untrimmed radial read and the
peak at the *last stored site*. All finite scans and arithmetic are on
actual words, also when the input LP vector is not feasible. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Bump.Exact Perturbation.Exact Adaptive
abbrev QRead:=Fraction×ℕ

def textNat (n:ℕ) : QRead:=
  let z:=emitSmall n;(integral z.1,z.2+z.1.length+3)
theorem textNat_read (n:ℕ) : (textNat n).1.valid ∧ (textNat n).1.read=n ∧
    (textNat n).1.width≤n+2 ∧ (textNat n).2≤32*(n+2)^2+(n+1)+3 := by
  let z:=emitSmall n; have C:=emitSmall_work n
  exact ⟨integral_valid _,(integral_read z.1).trans (congrArg (fun k:ℕ=>(k:ℚ)) (emitSmall_number n)),
    max_le (C.1.trans (by omega)) (by change 1≤n+2;omega),Nat.add_le_add_right (Nat.add_le_add C.2 C.1) 3⟩

def bookOp (o:CellOp) (a b:QRead):QRead:=
  let t:=o.apply a.1 b.1;(t.1,a.2+b.2+t.2+4)
def bookNat (n:ℕ) : QRead:=(bitsOf n,2*(bitsOf n).width+3)

theorem bookOp_read (o:CellOp) (a b:QRead) (A:a.1.valid) (B:b.1.valid) :
    (bookOp o a b).1.valid ∧ (bookOp o a b).1.read=o.mean a.1.read b.1.read := by
  let C:=o.limits a.1 b.1 (max a.1.width b.1.width) ⟨A,le_max_left ..⟩ ⟨B,le_max_right ..⟩
  exact ⟨C.1,C.2.1⟩
theorem bookOp_fee (o:CellOp) (a b:QRead) (w k:ℕ)
    (A:a.1.valid ∧ a.1.width≤w ∧ a.2≤k) (B:b.1.valid ∧ b.1.width≤w ∧ b.2≤k) :
    (bookOp o a b).1.width≤cellWidth w ∧ (bookOp o a b).2≤k+k+cellFee w+4 := by
  have C:=o.limits a.1 b.1 w ⟨A.1,A.2.1⟩ ⟨B.1,B.2.1⟩
  exact ⟨C.2.2.1,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add A.2.2 B.2.2) C.2.2.2) 4⟩

abbrev GoodRead (q:QRead) (v:ℚ):Prop:=q.1.valid ∧ q.1.read=v
theorem goodOp (o:CellOp) {a b:QRead} {p q:ℚ} (A:GoodRead a p) (B:GoodRead b q) :
    GoodRead (bookOp o a b) (o.mean p q) :=
  ⟨(bookOp_read o a b A.1 B.1).1,(bookOp_read o a b A.1 B.1).2.trans (congrArg₂ o.mean A.2 B.2)⟩
theorem goodLit (n:ℕ):GoodRead (bookNat n) n:=⟨bitsOf_valid _,bitsOf_read _⟩

def radialWord (v right D:QRead) :=
  bookOp .min (bookOp .max (bookNat 0) (bookOp .minus (bookOp .divide v D) (bookNat 10)))
    (bookOp .max (bookNat 0) (bookOp .minus (bookOp .divide right D) (bookNat 20)))

theorem radialWord_read {v right D:QRead} {a b c:ℚ} (A:GoodRead v a) (B:GoodRead right b) (C:GoodRead D c) :
    GoodRead (radialWord v right D) (min (max 0 (a/c-10)) (max 0 (b/c-20))) :=
  goodOp .min (goodOp .max (goodLit 0) (goodOp .minus (goodOp .divide A C) (goodLit 10)))
    (goodOp .max (goodLit 0) (goodOp .minus (goodOp .divide B C) (goodLit 20)))

def ampT (delta:QRead) (M:ℕ):=bookOp .times (bookOp .times (bookNat 10) (bookOp .times (bookNat 1000000) delta)) (textNat M)
theorem ampT_read {delta:QRead} {q:ℚ} (D:GoodRead delta q) (M:ℕ):GoodRead (ampT delta M) (ampScale q M) :=
  goodOp .times (goodOp .times (goodLit 10) (goodOp .times (goodLit 1000000) D))
    ⟨(textNat_read M).1,(textNat_read M).2.1⟩

variable {X I E L:Type} {N m M l:ℕ} {n:E→ℕ}

theorem sumValues_checked {α:Type} (f : α→Fraction×ℕ) (l : List α) (V : ∀u∈l,(f u).1.valid) :
    CertifiedTape (sumValues f l).1 ∧ (sumValues f l).1.read=(l.map (fun x=>(f x).1.read)).sum := by
  let v:=gather f l
  have H (z) (hz:z∈v.1) : z.valid := by
    rw [show v.1=l.map _ from gather_rows ..,List.mem_map] at hz
    obtain ⟨x,hx,rfl⟩:=hz;exact V x hx
  obtain ⟨F,Q⟩:=sumWire_read v.1 H
  refine ⟨F,?_⟩
  change (sumWire v.1).1.read=_
  rw [Q,show v.1=l.map _ from gather_rows ..,List.map_map];rfl

def pulseWord (part:Fin (N+1)→Bool→QRead) :=sumValues (fun j=>bookOp .plus (part j false) (part j true)) (List.finRange (N+1))
theorem pulseWord_read (T:Tables X I L E N m n) [DecidableEq X] (y:Point m) (e:E) (x:X)
    (part:Fin (N+1)→Bool→QRead) (P:∀j u,GoodRead (part j u) (T.part M y e j u x)) :
    GoodRead (pulseWord part) (T.pulse M y e x) := by
  let f (j:Fin (N+1)):=bookOp .plus (part j false) (part j true)
  let d (j:Fin (N+1)):=T.part M y e j false x+T.part M y e j true x
  have H (j):GoodRead (f j) (d j):=goodOp .plus (P j false) (P j true)
  obtain ⟨V,Z⟩:=sumValues_checked f (List.finRange (N+1)) (fun j _=>(H j).1)
  have A:((List.finRange (N+1)).map (fun i=>(f i).1.read))=(List.finRange (N+1)).map d :=
    List.map_congr_left.mpr (fun j _=>(H j).2)
  rw [A,←List.ofFn_eq_map,List.sum_ofFn] at Z;exact ⟨V.1,Z⟩

def lipschitzWord (l M:ℕ):=bookOp .times (bookOp .plus (textNat l) (bookNat 4)) (textNat M)
def amplitudeWord (b:QRead) (l M:ℕ):=bookOp .times (bookOp .times (bookNat 1000) (bookOp .times b b)) (lipschitzWord l M)
def longWord (b amp peak lip:QRead) (nV:ℕ):=bookOp .times (bookOp .times (bookNat 100) b) (bookOp .plus (bookNat 1)
  (bookOp .plus (bookOp .times amp peak) (bookOp .times lip (textNat nV))))

theorem lipschitzWord_read (l M:ℕ):GoodRead (lipschitzWord l M) (((l+4:ℕ):ℚ)*M) := by
  have H (n) :GoodRead (textNat n) (n:ℚ):=⟨(textNat_read n).1,(textNat_read n).2.1⟩
  have C:=goodOp .times (goodOp .plus (H l) (goodLit 4)) (H M)
  simpa only [lipschitzWord,CellOp.mean,Nat.cast_add,Nat.cast_ofNat] using C
theorem amplitudeWord_read {b:QRead} {r:ℚ} (B:GoodRead b r) (l M:ℕ):
    GoodRead (amplitudeWord b l M) (1000*r^2*(((l+4:ℕ):ℚ)*M)) := by
  simpa only [amplitudeWord,CellOp.mean,pow_two,Nat.cast_ofNat] using goodOp .times
    (goodOp .times (goodLit 1000) (goodOp .times B B)) (lipschitzWord_read l M)

theorem longWord_read {b amp peak lip:QRead} {a c d f:ℚ}
    (B:GoodRead b a) (C:GoodRead amp c) (P:GoodRead peak d) (L:GoodRead lip f) (nV:ℕ) :
    GoodRead (longWord b amp peak lip nV) (100*a*(1+(c*d+f*nV))) :=
  goodOp .times (goodOp .times (goodLit 100) B) (goodOp .plus (goodLit 1)
    (goodOp .plus (goodOp .times C P) (goodOp .times L ⟨(textNat_read nV).1,(textNat_read nV).2.1⟩)))

#print axioms radialWord_read
#print axioms pulseWord_read
#print axioms amplitudeWord_read
end KiwiLean.R412.BitWork
