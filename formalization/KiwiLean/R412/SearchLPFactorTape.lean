import KiwiLean.R412.SearchFractionCompareCost
import KiwiLean.R412.LPNormalize

/-! The scale selector for a cached, exactly computed squared row norm.
Doubling is a single low-zero prepend, never a transition iterated a
number of times proportional to the numerical value of the factor. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

def integral (v : Word) : Fraction := ⟨⟨false,v⟩,[true]⟩
theorem integral_valid (v : Word) : (integral v).valid := by change 0<value [true]; decide
theorem integral_read (v : Word) : (integral v).read=(value v:ℚ) := by
  simp [integral,Fraction.read,Signed.read,value,Rat.mkRat_eq_div]
theorem integral_width (v : Word) : (integral v).width=max v.length 1 := rfl

def checkNorm (z : Fraction) (r : Word) : Bool×ℕ :=
  let a := integral r
  let p := mulQ a a; let q := mulQ p.1 z
  let b := leQ (integral [true]) q.1
  (b.1,p.2+q.2+b.2+5)

theorem checkNorm_read (z : Fraction) (r : Word) :
    (checkNorm z r).1=true ↔ 1≤(value r:ℚ)^2*z.read := by
  change (leQ _ _).1=true ↔ _
  rw [leQ_read (integral_valid _) (mulQ_valid ..),mulQ_read,mulQ_read,integral_read,integral_read]
  simp [value,pow_two]

def factorTape (z : Fraction) : ℕ → Word×ℕ
  | 0 => ([true],2)
  | j+1 =>
    let r := factorTape z j
    let h := checkNorm z r.1
    (if h.1 then r.1 else false::r.1,r.2+h.2+3)

theorem factorTape_length (z : Fraction) (j : ℕ) : (factorTape z j).1.length≤j+1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [factorTape]; split
    · exact ih.trans (Nat.le_succ _)
    exact Nat.succ_le_succ ih

open Adaptive.Rescale
theorem factorTape_reads {m : ℕ} (x : Adaptive.Point m) (z : Fraction) (hz : z.read=size x) (j : ℕ) :
    value (factorTape z j).1=factor x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let r := factorTape z j
    have H := checkNorm_read z r.1
    change value r.1=factor x j at ih
    rw [ih,hz] at H
    cases t : (checkNorm z r.1).1
    · have hlt : (factor x j:ℚ)^2*size x<1 := lt_of_not_ge (fun h => by have := H.mpr h; simp [t] at this)
      change value (if (checkNorm z r.1).1 then r.1 else false::r.1)=factor x (j+1)
      rw [t,factor,ite_eq_left hlt]; simp [value,ih]
    have hn := not_lt_of_ge (H.mp t)
    change value (if (checkNorm z r.1).1 then r.1 else false::r.1)=factor x (j+1)
    rw [t,factor,ite_eq_right hn]; exact ih

def normCharge (B : ℕ) := let k := 10*(B+2)
                          3*qUnit k+5*(3*k+2)+16

theorem checkNorm_work (z : Fraction) (r : Word) (w : ℕ) (hz : z.width≤w) (hr : r.length≤w) (hw : 1≤w) :
    (checkNorm z r).2+3≤normCharge w := by
  let a := integral r; let p := mulQ a a; let q := mulQ p.1 z; let k := 10*(w+2)
  have ak : a.width≤w := max_le hr hw
  have P : p.1.width≤3*w+1 := raw_prod_width ak ak
  have Zk : z.width≤3*w+1 := hz.trans (by omega)
  have Q : q.1.width≤3*(3*w+1)+1 := raw_prod_width P Zk
  have wk : w≤k := by dsimp [k]; omega
  have pl : p.2≤qUnit k := mulQ_work _ _ (ak.trans wk) (ak.trans wk)
  have ql : q.2≤qUnit k := mulQ_work _ _ (P.trans (by dsimp [k]; omega)) (hz.trans wk)
  have k1 : (integral [true]).width≤k := (by change 1≤k; omega)
  have kl : (leQ (integral [true]) q.1).2≤qUnit k+5*(3*k+2)+7 :=
    leQ_work _ _ k1 (Q.trans (by dsimp [k]; omega))
  change p.2+q.2+(leQ (integral [true]) q.1).2+5+3≤3*qUnit k+5*(3*k+2)+16
  omega

theorem factorTape_work (z : Fraction) (L w : ℕ) (hz : z.width≤w) (j : ℕ) (hj : j≤L) :
    (factorTape z j).2≤2+j*normCharge (w+L+2) := by
  induction j with
  | zero => simp [factorTape]
  | succ j ih =>
    have step := checkNorm_work z (factorTape z j).1 (w+L+2) (hz.trans (by omega))
      ((factorTape_length z j).trans (by omega)) (by omega)
    have old := ih (by omega)
    change (factorTape z j).2+(checkNorm z (factorTape z j).1).2+3≤_
    rw [Nat.succ_mul]; omega

#print axioms factorTape_reads
#print axioms factorTape_work
end KiwiLean.R412.BitWork
