import KiwiLean.R412.SearchTapeWinner
import KiwiLean.R412.SearchTapeDrawSplit

/-! Materialize every chosen centre once. Querying the resulting name or
testing that two vertices have the same centre is a physical key-table
scan, not a second invocation of the complete election. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Shifts Shifts.Exact
variable {X : Type} {M : ℕ}

def voted (p : Fraction) (xs : List X) (coins : Fin M→X→Word×ℕ) (d : X→X→Fraction×ℕ)
    (key : Fin M×X) :=
  let score (b : X) := let a:=coins key.1 b; let v:=d key.2 b; let r:=storedScore M a.1 p v.1
                       (r.1,a.2+v.2+r.2+3)
  let t:=bestWord score key.2 xs
  (t.1.1,t.2+2)

theorem voted_read (p : Fraction) (xs : List X) (coins : Fin M→X→Word×ℕ) (d : X→X→Fraction×ℕ)
    (D : X→X→ℚ) (u : Batch X M) (pr : ℚ) (pv : p.read=pr)
    (cv : ∀i x,value (coins i x).1=(u i x).val) (ok : ∀x y,(d x y).1.valid)
    (dv : ∀x y,(d x y).1.read=D x y) (key : Fin M×X) :
    (voted p xs coins d key).1=best D pr xs (u key.1) key.2 := by
  let score (b : X) := let a:=coins key.1 b; let v:=d key.2 b; let r:=storedScore M a.1 p v.1
                       (r.1,a.2+v.2+r.2+3)
  apply (bestWord_read score (scoreQ D pr (u key.1) key.2) _ key.2 xs).1
  intro b
  have H:=storedScore_read M (coins key.1 b).1 (p:=p) (ok key.2 b)
  refine ⟨H.1,?_⟩
  change (storedScore M _ _ _).1.read=_
  rw [H.2,pv,cv,dv]; rfl

def winnerCap (M w : ℕ) := 3*(3*(w+M+6)+1)+2
theorem storedScore_width (p d : Fraction) (u : Word) (w : ℕ)
    (pw : p.width≤w) (dw : d.width≤w) (hw : u.length≤M+5) :
    (storedScore M u p d).1.width≤winnerCap M w := by
  let k:=levelWord M u; let a:=w+M+6;let t:=mulQ p (integral k.1)
  have L:=(levelWord_fee M u hw).1
  have I : (integral k.1).width≤a := by
    rw [integral_width]; change k.1.length≤M+5 at L
    exact max_le (L.trans (by dsimp only [a]; omega)) (by dsimp only [a]; omega)
  have W : t.1.width≤3*a+1 := raw_prod_width (pw.trans (by dsimp only [a]; omega)) I
  exact raw_sum_width W (show (flipQ d).width≤3*a+1 from dw.trans (by dsimp only [a]; omega))

def voteBill (n M w c k : ℕ) :=
  let K:=c+k+scoreBill M w+3; let z:=winnerCap M w
  K+2+n*(K+(qUnit z+5*(3*z+2)+7)+4)+2

theorem voted_work (p : Fraction) (xs : List X) (coins : Fin M→X→Word×ℕ) (d : X→X→Fraction×ℕ)
    (w c k : ℕ) (pw : p.width≤w) (cc : ∀i x,(coins i x).2≤c) (cf : ∀i x,(coins i x).1.length≤M+5)
    (df : ∀x y,(d x y).1.width≤w) (dc : ∀x y,(d x y).2≤k) (key : Fin M×X) :
    (voted p xs coins d key).2≤voteBill xs.length M w c k := by
  let score (b : X) := let a:=coins key.1 b; let v:=d key.2 b; let r:=storedScore M a.1 p v.1
                       (r.1,a.2+v.2+r.2+3)
  have K (x:X) : (score x).1.width≤winnerCap M w ∧ (score x).2≤c+k+scoreBill M w+3 := by
    refine ⟨storedScore_width _ _ _ w pw (df ..) (cf ..),?_⟩
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (cc ..) (dc ..))
      (storedScore_fee M w _ p _ (cf ..) pw (df ..))) 3
  exact Nat.add_le_add_right (bestWord_work score _ _ K key.2 xs).2 2

def voteTable (p : Fraction) (xs : List X) (coins : Fin M→X→Word×ℕ) (d : X→X→Fraction×ℕ) :=
  tabKeys (voted p xs coins d) ((List.finRange M) ×ˢ xs)

def readName (table : List ((Fin M×X)×X)) (eq : (Fin M×X)→(Fin M×X)→Bool×ℕ)
    (root : X) (i : Fin M) (x : X) := firstCell eq root (i,x) table

def namedAt (read : Fin M→X→X×ℕ) (eq : X→X→Bool×ℕ) (i : Fin M) (x y : X) :=
  let v:=read i x;let e:=eq v.1 y
  (e.1,v.2+e.2+2)

def sameAt (read : Fin M→X→X×ℕ) (eq : X→X→Bool×ℕ) (i : Fin M) (x y : X) :=
  let u:=read i x;let v:=read i y;let e:=eq u.1 v.1
  (e.1,u.2+v.2+e.2+3)

theorem voteTable_size (p : Fraction) (xs : List X) (coins : Fin M→X→Word×ℕ) (d : X→X→Fraction×ℕ) :
    (voteTable p xs coins d).1.length=M*xs.length := by
  rw [voteTable,tabKeys,gather_rows,List.length_map,List.length_product,List.length_finRange]

theorem voteTable_read (p : Fraction) (xs : List X) (coins : Fin M→X→Word×ℕ) (d : X→X→Fraction×ℕ)
    (eq : (Fin M×X)→(Fin M×X)→Bool×ℕ) (root:X) (E : ∀u v,(eq u v).1=true ↔ u=v)
    (cover : ∀x,x∈xs) (i : Fin M) (x : X) :
    (readName (voteTable p xs coins d).1 eq root i x).1=(voted p xs coins d (i,x)).1 :=
  firstCell_printed eq E root _ _ (i,x) (List.mem_product.mpr ⟨List.mem_finRange i,cover x⟩)

theorem namedAt_correct (read : Fin M→X→X×ℕ) (q : Fin M→X→X) (eq : X→X→Bool×ℕ)
    (V : ∀i x,(read i x).1=q i x) (E : ∀u v,(eq u v).1=true ↔ u=v) (i : Fin M) (x y : X) :
    ((namedAt read eq i x y).1=true ↔ q i x=y) ∧ ((sameAt read eq i x y).1=true ↔ q i x=q i y) := by
  exact ⟨(E ..).trans (by rw [V]),(E ..).trans (by rw [V,V])⟩

#print axioms voted_read
#print axioms voted_work
#print axioms voteTable_read
end KiwiLean.R412.BitWork
