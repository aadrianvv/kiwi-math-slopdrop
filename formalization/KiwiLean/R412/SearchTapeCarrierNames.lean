import KiwiLean.R412.SearchTapeMemo
import KiwiLean.R412.SearchTapePartitionCheck
import KiwiLean.R412.RationalBatches

/-! First actual colour-class member and first padding index. Both are ordered
scans of input vertex/level records, including the prescribed fallbacks;
the resulting split stores finite tables, not callbacks that recompute the trial. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Shifts Shifts.Exact
variable {X α : Type} {M : ℕ}

def seekWhere (d : α) (f : α→Bool×ℕ) : List α→α×ℕ
  | []=>(d,1)
  | a::r=>let u:=f a
          if u.1 then (a,u.2+2) else let v:=seekWhere d f r; (v.1,u.2+v.2+3)

theorem seekWhere_cost (d : α) (f : α→Bool×ℕ) (l : List α) (k : ℕ) (h : ∀j∈l,(f j).2≤k) :
    (seekWhere d f l).2≤1+l.length*(k+3) := by
  induction l with
  | nil=>simp [seekWhere]
  | cons a r ih=>
    have H:=h a (List.mem_cons_self ..)
    have T:=ih (fun u e=>h u (List.mem_cons_of_mem _ e))
    rw [seekWhere,List.length_cons,Nat.succ_mul]; dsimp only
    split <;> omega

theorem seekWhere_named [DecidableEq X] (q : X→X) (y : X) (p : X→Bool×ℕ)
    (e : ∀a,(p a).1=true ↔ q a=y) (l : List X) :
    (seekWhere y p l).1=Bump.Tower.first q y l := by
  induction l with
  | nil=>rfl
  | cons a t ih=>
    rw [seekWhere,Bump.Tower.first]; dsimp only
    by_cases h : (p a).1=true
    · rw [ite_eq_left h,ite_eq_left ((e a).mp h)]
    rw [ite_eq_right h,ite_eq_right (mt (e a).mpr h)]; exact ih

theorem seekWhere_pad (hM : 0<M) (p : Fin M→Bool×ℕ) (g : Fin M→Bool)
    (E : ∀i,(p i).1=g i) (l : List (Fin M)) :
    (seekWhere ⟨0,hM⟩ p l).1=seek hM g l := by
  induction l with
  | nil=>rfl
  | cons i l ih=>
    rw [seekWhere,seek]; dsimp only; rw [E]
    cases g i <;> simp [ih]

def nameOne (xs : List X) (colour : Fin M→X→X×ℕ) (named : Fin M→X→X→Bool×ℕ)
    (ix : Fin M×X) :=
  let v:=colour ix.1 ix.2
  let k:=seekWhere v.1 (fun a=>named ix.1 a v.1) xs
  (k.1,v.2+k.2+3)

def padOne (hM : 0<M) (xs : List X) (near : X→X→Bool×ℕ) (same : Fin M→X→X→Bool×ℕ) (x : X) :=
  let s:=seekWhere ⟨0,hM⟩ (fun i=>paddedQ xs near (same i) x) (List.finRange M)
  (s.1,s.2+(M+1)*(M+2)+3)

structure SplitRows (X : Type) (M : ℕ) where
  names : List ((Fin M×X)×X)
  pads : List (X×Fin M)

def storeSplit (hM : 0<M) (xs : List X) (colour : Fin M→X→X×ℕ)
    (named same : Fin M→X→X→Bool×ℕ) (near : X→X→Bool×ℕ) :=
  let keys:=(List.finRange M) ×ˢ xs
  let n:=tabKeys (nameOne xs colour named) keys
  let p:=tabKeys (padOne hM xs near same) xs
  (SplitRows.mk n.1 p.1,n.2+p.2+(M+1)*(M+2)+(M+1)*(xs.length+2)+5)

theorem nameOne_eq [DecidableEq X] (xs : List X) (q : Fin M→X→X)
    (colour : Fin M→X→X×ℕ) (named : Fin M→X→X→Bool×ℕ)
    (V : ∀i x,(colour i x).1=q i x) (F : ∀i x y,(named i x y).1=true ↔ q i x=y) (ix : Fin M×X) :
    (nameOne xs colour named ix).1=Bump.Tower.code xs q ix.1 ix.2 := by
  change (seekWhere (colour ix.1 ix.2).1 _ xs).1=_
  rw [V]; exact seekWhere_named _ _ _ (fun a=>F _ a _) xs

theorem padOne_eq [Fintype X] [DecidableEq X] (hM : 0<M) (xs : List X) (cover : ∀x,x∈xs)
    (d : X→X→ℚ) (p : ℚ) (q : Fin M→X→X) (near : X→X→Bool×ℕ) (same : Fin M→X→X→Bool×ℕ)
    (N : ∀x y,(near x y).1=true ↔ d x y≤p) (E : ∀i x y,(same i x y).1=true ↔ q i x=q i y) (x : X) :
    (padOne hM xs near same x).1=padIndex d p q hM x :=
  seekWhere_pad hM _ _ (fun i=>paddedQ_spec xs cover near (same i) d p (q i) N (E i) x) _

def splitBill (n M k : ℕ) :=
  let nfee:=k+loopBill n k+3
  let pfee:=loopBill M (loopBill n (2*k+3))+(M+1)*(M+2)+3
  (1+(M*n)*(nfee+5))+(1+n*(pfee+5))+(M+1)*(M+2)+(M+1)*(n+2)+5

theorem storeSplit_cost (hM : 0<M) (xs : List X) (colour : Fin M→X→X×ℕ)
    (named same : Fin M→X→X→Bool×ℕ) (near : X→X→Bool×ℕ)
    (k : ℕ) (V : ∀i x,(colour i x).2≤k) (F : ∀i x y,(named i x y).2≤k)
    (E : ∀i x y,(same i x y).2≤k) (N : ∀x y,(near x y).2≤k) :
    (storeSplit hM xs colour named same near).2≤splitBill xs.length M k := by
  let n:=xs.length; let nfee:=k+loopBill n k+3; let pfee:=loopBill M (loopBill n (2*k+3))+(M+1)*(M+2)+3
  have B (ix : Fin M×X) : (nameOne xs colour named ix).2≤nfee :=
    Nat.add_le_add_right (Nat.add_le_add (V ..) (seekWhere_cost _ _ xs k (fun a _=>F _ a _))) 3
  have P (x:X) (i:Fin M) : (paddedQ xs near (same i) x).2≤loopBill n (2*k+3) :=
    (finiteQ_charge _ xs (2*k+3) (by intro y _; change _+_+3≤_; have:=N x y; have:=E i y x; omega)).1
  have Q (x:X) : (padOne hM xs near same x).2≤pfee := by
    have H:=seekWhere_cost (⟨0,hM⟩ : Fin M) (fun i=>paddedQ xs near (same i) x) (List.finRange M)
      (loopBill n (2*k+3)) (fun i _=>P x i)
    rw [List.length_finRange] at H
    exact Nat.add_le_add_right (Nat.add_le_add_right H _) _
  have K:=tabKeys_cost (nameOne xs colour named) ((List.finRange M) ×ˢ xs) nfee (fun i _=>B i)
  have L:=tabKeys_cost (padOne hM xs near same) xs pfee (fun x _=>Q x)
  rw [List.length_product,List.length_finRange] at K
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add K L) _) _) _

#print axioms nameOne_eq
#print axioms padOne_eq
#print axioms storeSplit_cost
end KiwiLean.R412.BitWork
