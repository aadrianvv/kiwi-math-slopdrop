import KiwiLean.R412.SearchBitDivision

/-! Trim high zeros after each division so successive stored remainders have
their true bit width. Two Euclidean steps at least halve the larger operand. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

def trim : Word → Word × ℕ
  | [] => ([],1)
  | x::a => let t := trim a
            (if t.1.isEmpty && !x then [] else x::t.1,t.2+5)

theorem trim_val (a : Word) : value (trim a).1=value a ∧ (trim a).2=1+5*a.length := by
  induction a with
  | nil => simp [trim,value]
  | cons x a h =>
    rw [trim]; cases k : (trim a).1 <;> cases x <;> simp [value,k,Nat.mul_succ] at * <;> omega

theorem trim_empty (a : Word) : (trim a).1=[] ↔ value a=0 := by
  induction a with
  | nil => simp [trim,value]
  | cons x a h =>
    cases k : (trim a).1 <;> cases x <;> simp [trim,value,k] at * <;> omega

theorem trim_high (a : Word) (hn : (trim a).1≠[]) : 2^((trim a).1.length-1)≤value a := by
  induction a with
  | nil => simp [trim] at hn
  | cons x a h =>
    cases k : (trim a).1 with
    | nil => cases x <;> simp [trim,k,value] at *
    | cons t ts =>
      have H := h (by simp [k]); rw [k] at H
      cases x <;> simp [trim,k,value,pow_succ] at * <;> omega

theorem trim_width (a : Word) {w : ℕ} (h : value a<2^w) : (trim a).1.length≤w := by
  by_contra! hh
  have hn : (trim a).1≠[] := by intro e; simp [e] at hh
  have H := trim_high a hn
  have pw := Nat.pow_le_pow_right (show 1≤2 by decide) (show w≤(trim a).1.length-1 by omega)
  omega

private theorem half_mod {a b : ℕ} (hp : 0<b) (hb : b≤a) : 2*(a%b)<a := by
  have h := Nat.mod_lt a hp
  have d := Nat.mod_add_div a b
  have q : 1≤a/b := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hb)
  have t := Nat.mul_le_mul_left b q
  simp only [Nat.mul_one] at t
  omega

private theorem gcd_step (a b : ℕ) : a.gcd b=b.gcd (a%b) := by
  rw [Nat.gcd_comm a b,Nat.gcd_rec b a,Nat.gcd_comm (a%b) b]

def euclid : ℕ → Word → Word → Word × ℕ
  | 0,a,_ => (a,1)
  | k+1,a,b =>
    let t := trim b
    if t.1.isEmpty then (a,t.2+1) else
    let u := divide t.1 a
    let r := trim u.1.2
    if r.1.isEmpty then (t.1,t.2+u.2+r.2+2) else
    let v := divide r.1 t.1
    let s := trim v.1.2
    let e := euclid k r.1 s.1
    (e.1,t.2+u.2+r.2+v.2+s.2+e.2+4)

theorem euclid_correct (k : ℕ) (a b : Word) (ord : value b≤value a) (cap : value a<2^k) :
    value (euclid k a b).1=(value a).gcd (value b) := by
  induction k generalizing a b with
  | zero =>
    have z : value a=0 := by simpa using cap
    have t : value b=0 := by omega
    simp [euclid,z,t]
  | succ k ih =>
    let t := trim b
    have bt : value t.1=value b := (trim_val b).1
    by_cases small : t.1=[]
    · have h0 := (trim_empty b).mp small
      simp [euclid,show (trim b).1=[] from small,h0]
    have hp : 0<value t.1 := by rw [bt]; exact Nat.pos_of_ne_zero (fun h => small ((trim_empty b).mpr h))
    let u := divide t.1 a
    let r := trim u.1.2
    have rv : value r.1=value a%value b := (trim_val u.1.2).1.trans ((divide_exact t.1 a hp).2.trans (by rw [bt]))
    have hsmall : t.1.isEmpty=false := by simpa using small
    by_cases zero : r.1=[]
    · have z : value a%value b=0 := rv.symm.trans (by rw [zero]; rfl)
      simp only [euclid,show (trim b).1.isEmpty=false from hsmall,Bool.false_eq_true,ite_false,
        show (trim (divide (trim b).1 a).1.2).1=[] from zero,List.isEmpty_nil,ite_true]
      rw [gcd_step (value a) (value b),z,Nat.gcd_zero_right,bt]
    have rp : 0<value r.1 := Nat.pos_of_ne_zero (fun h => zero ((trim_empty u.1.2).mpr ((trim_val u.1.2).1.symm.trans h)))
    let v := divide r.1 t.1
    let s := trim v.1.2
    have sv : value s.1=value b%(value r.1) := (trim_val v.1.2).1.trans ((divide_exact r.1 t.1 rp).2.trans (by rw [bt]))
    have capr : value r.1<2^k := by
      have H := half_mod (bt ▸ hp) ord
      rw [pow_succ] at cap
      omega
    have hs : value s.1≤value r.1 := sv.le.trans (Nat.mod_lt _ rp).le
    have he := ih r.1 s.1 hs capr
    have zn : r.1.isEmpty=false := by simpa using zero
    rw [euclid]
    simp only [show (trim b).1.isEmpty=false from hsmall,
      show (trim (divide (trim b).1 a).1.2).1.isEmpty=false from zn,Bool.false_eq_true,ite_false]
    exact he.trans ((congrArg (Nat.gcd (value r.1)) sv).trans ((gcd_step _ _).symm.trans
      ((congrArg (Nat.gcd (value b)) rv).trans (gcd_step _ _).symm)))

#print axioms trim_width
#print axioms euclid_correct
end KiwiLean.R412.BitWork
