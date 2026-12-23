import KiwiLean.R412.SearchTapeFiniteTests
import KiwiLean.R412.SearchTapePivot
import KiwiLean.R412.PartitionTest

/-! The three actual partition tests, including the number of distinct
nearby representatives. Uniform bounds do not assume that the supplied
distance table, colouring or trial is a valid metric partition. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Shifts.Exact
variable {X : Type} [Fintype X] [DecidableEq X] {M : ℕ}

def paddedQ (xs : List X) (near same : X→X→Bool×ℕ) (x : X) :=
  everyQ (fun y=>let n:=near x y; let k:=same y x; (!n.1||k.1,n.2+k.2+3)) xs

theorem paddedQ_spec (xs : List X) (cover : ∀x,x∈xs) (near same : X→X→Bool×ℕ)
    (d : X→X→ℚ) (p : ℚ) (q : X→X)
    (N : ∀x y,(near x y).1=true ↔ d x y≤p) (E : ∀x y,(same x y).1=true ↔ q x=q y) (x : X) :
    (paddedQ xs near same x).1=pads d p q x := by
  apply Bool.eq_iff_iff.mpr
  rw [paddedQ,everyQ_true,pads,decide_eq_true_iff]
  constructor
  · intro h y n
    have H:=h y (cover y)
    simpa [(N _ _).mpr n,E] using H
  intro h y _
  by_cases n:(near x y).1=true
  · simp [n,(E _ _).mpr (h y ((N _ _).mp n))]
  simp [n]

def checkPartition (xs : List X)
    (near small : X→X→Bool×ℕ) (same named : Fin M→X→X→Bool×ℕ) :=
  let layers:=List.finRange M; let cap:=List.replicate M ()
  let a:=everyQ (fun i=>everyQ (fun x=>everyQ (fun y=>
    let e:=same i x y; let u:=small x y; (!e.1||u.1,e.2+u.2+3)) xs) xs) layers
  let b:=everyQ (fun x=>anyQ (fun i=>paddedQ xs near (same i) x) layers) xs
  let c:=everyQ (fun i=>everyQ (fun x=>
    let n:=imageMarks (near x) (named i) xs xs
    let e:=shorter cap n.1
    (!e.1,n.2+e.2+3)) xs) layers
  (a.1&&b.1&&c.1,a.2+b.2+c.2+(M+1)*(M+2)+M+8)

theorem checkPartition_read (xs : List X) (cover : ∀x,x∈xs) (once : xs.Nodup)
    (near small : X→X→Bool×ℕ) (same named : Fin M→X→X→Bool×ℕ)
    (d : X→X→ℚ) (U : ℚ) (q : Fin M→X→X) (N : ∀x y,(near x y).1=true ↔ d x y≤U/(8*M))
    (S : ∀x y,(small x y).1=true ↔ d x y<U)
    (E : ∀i x y,(same i x y).1=true ↔ q i x=q i y)
    (F : ∀i x y,(named i x y).1=true ↔ q i x=y) : (checkPartition xs near small same named).1=test d U q := by
  apply Bool.eq_iff_iff.mpr
  have P (x:X) (i:Fin M) := paddedQ_spec xs cover near (same i) d (U/(8*M)) (q i) N (E i) x
  have card (x:X) (i:Fin M) :=imageMarks_exact (near x) (named i) xs xs cover cover once (q i) (F i)
  have size (i : Fin M) (x : X) :
      (!(shorter (List.replicate M ()) (imageMarks (near x) (named i) xs xs).1).1)=true ↔
      ((Finset.univ.filter (fun y=>d x y≤U/(8*M))).image (q i)).card≤M := by
    have K:=(shorter_spec (List.replicate M ()) (imageMarks (near x) (named i) xs xs).1).1
    rw [List.length_replicate,card] at K
    simp only [N] at K
    cases t:(shorter (List.replicate M ()) (imageMarks (near x) (named i) xs xs).1).1 <;> simp_all
  have imp (i : Fin M) (x y : X) : (!(same i x y).1||(small x y).1)=true ↔ (q i x=q i y → d x y<U) := by
    by_cases v : (same i x y).1=true
    · have hq := (E i x y).mp v
      simpa [v,hq] using S x y
    have neq : q i x≠q i y := mt (E i x y).mpr v
    simp [Bool.eq_false_iff.mpr v,neq]
  simp only [checkPartition,test,Bool.and_eq_true,everyQ_true,anyQ_true,
    List.mem_finRange,cover,forall_const,true_and,decide_eq_true_iff,P,size,imp]

def loopBill (v k : ℕ) := 1+v*(k+3)
def partitionBill (n M k : ℕ) :=
  let pad:=loopBill n (2*k+3); let marks:=loopBill n (loopBill n (2*k+3))
  loopBill M (loopBill n pad)+loopBill n (loopBill M pad)+
    loopBill M (loopBill n (marks+(2*M+2)+3))+(M+1)*(M+2)+M+8

omit [Fintype X] [DecidableEq X] in
theorem checkPartition_work (xs : List X) (near small : X→X→Bool×ℕ) (same named : Fin M→X→X→Bool×ℕ)
    (k : ℕ) (N : ∀x y,(near x y).2≤k) (S : ∀x y,(small x y).2≤k)
    (E : ∀i x y,(same i x y).2≤k) (F : ∀i x y,(named i x y).2≤k) :
    (checkPartition xs near small same named).2≤partitionBill xs.length M k := by
  let n:=xs.length; let layers:=List.finRange M; let cap:=List.replicate M ()
  have all {α : Type} (v : List α) (f : α→Bool×ℕ) (K:ℕ) (h:∀a∈v,(f a).2≤K) :
      (everyQ f v).2≤loopBill v.length K := (finiteQ_charge f v K h).1
  have existsQ {α : Type} (v : List α) (f : α→Bool×ℕ) (K:ℕ) (h:∀a∈v,(f a).2≤K) :
      (anyQ f v).2≤loopBill v.length K := (finiteQ_charge f v K h).2.1
  have ll : layers.length=M:=List.length_finRange
  have P (x) (i : Fin M) : (paddedQ xs near (same i) x).2≤loopBill n (2*k+3) :=
    all _ _ _ (by intro a _; change _+_+3≤_; have := N x a; have := E i a x; omega)
  let a:=everyQ (fun i=>everyQ (fun x=>everyQ (fun y=>
    let e:=same i x y; let u:=small x y; (!e.1||u.1,e.2+u.2+3)) xs) xs) layers
  let b:=everyQ (fun x=>anyQ (fun i=>paddedQ xs near (same i) x) layers) xs
  let c:=everyQ (fun i=>everyQ (fun x=>let t:=imageMarks (near x) (named i) xs xs
    let e:=shorter cap t.1; (!e.1,t.2+e.2+3)) xs) layers
  have A : a.2≤loopBill layers.length (loopBill n (loopBill n (2*k+3))) :=
    all _ _ _ (fun i _=>all _ _ _ (fun x _=>all _ _ _ (by intro y _; change _+_+3≤_; have := E i x y; have := S x y; omega)))
  have B : b.2≤loopBill n (loopBill layers.length (loopBill n (2*k+3))) :=
    all _ _ _ (fun x _=>existsQ _ _ _ (fun i _=>P x i))
  have C : c.2≤loopBill layers.length (loopBill n (loopBill n (loopBill n (2*k+3))+(2*M+2)+3)) := by
    apply all _ _ _; intro i _; apply all _ _ _; intro x _
    have I:=imageMarks_work (near x) (named i) xs xs k k (fun y _=>N x y) (fun u _ v _=>F i u v)
    have J:=(shorter_spec cap (imageMarks (near x) (named i) xs xs).1).2
    have cc : cap.length=M := List.length_replicate ..
    rw [show k+k+6=2*k+3+3 by omega] at I
    rw [cc] at J
    exact Nat.add_le_add_right (Nat.add_le_add I J) 3
  rw [ll] at A B C; exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add A B) C) _) _) _

#print axioms checkPartition_read
#print axioms checkPartition_work
end KiwiLean.R412.BitWork
