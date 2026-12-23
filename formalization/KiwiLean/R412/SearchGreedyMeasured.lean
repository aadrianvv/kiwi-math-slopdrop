import KiwiLean.R412.SearchUnacceptedPaths

/-! Addressed work for the greedy insertion itself. Iterations read the
same distance table twice per competing pair, choose the very same first
minimum on ties, then splice and erase at the first matching indices. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.Routing.Greedy
variable {X : Type} [DecidableEq X]

def leastQ (d : X→X→ℕ×ℕ) (p : X×X) : List (X×X)→(X×X)×ℕ
  | [] => (p,1)
  | q::l => let a:=d q.1 q.2; let b:=d p.1 p.2
            let z:=leastQ d (if a.1<b.1 then q else p) l
            (z.1,a.2+b.2+z.2+4)

omit [DecidableEq X] in
theorem leastQ_value (d : X→X→ℕ×ℕ) (p : X×X) (l : List (X×X)) :
    (leastQ d p l).1=least (fun x y => (d x y).1) p l := by
  induction l generalizing p with
  | nil => rfl
  | cons q l ih => exact ih _

omit [DecidableEq X] in
theorem leastQ_work (d : X→X→ℕ×ℕ) (p : X×X) (l : List (X×X)) (D : ℕ) (hh : ∀u v,(d u v).2≤D) :
    (leastQ d p l).2≤1+l.length*(2*D+4) := by
  induction l generalizing p with
  | nil => simp [leastQ]
  | cons q l ih =>
    let k := if (d q.1 q.2).1<(d p.1 p.2).1 then q else p
    have H := ih k; have A := hh q.1 q.2; have B := hh p.1 p.2
    change (d q.1 q.2).2+(d p.1 p.2).2+(leastQ d k l).2+4≤1+(l.length+1)*(2*D+4)
    rw [Nat.succ_mul]; omega

def splice (x y : X) : List X→List X×ℕ
  | [] => ([y],1)
  | a::r => if a=x then (a::y::r,3) else let z:=splice x y r; (a::z.1,z.2+3)

def dropFirst (y : X) : List X→List X×ℕ
  | [] => ([],1)
  | a::r => if a=y then (r,2) else let z:=dropFirst y r; (a::z.1,z.2+3)

theorem splice_read (x y : X) (l : List X) : (splice x y l).1=place x y l ∧
    (splice x y l).2≤1+3*l.length := by
  induction l with
  | nil => simp [splice,place]
  | cons a r h => by_cases e : a=x <;> simp [splice,place,e,h.1] <;> omega

theorem drop_read (y : X) (l : List X) : (dropFirst y l).1=l.erase y ∧
    (dropFirst y l).2≤1+3*l.length := by
  induction l with
  | nil => simp [dropFirst]
  | cons a r h =>
    by_cases e : a=y
    · subst a; simp [dropFirst]; omega
    simp [dropFirst,e,h.1]; omega

def runQ (d : X→X→ℕ×ℕ) : ℕ→List X→List X→List X×ℕ
  | 0,l,_ => (l,1)
  | _+1,l,[] => (l,1)
  | _+1,[],r => (r,1)
  | k+1,x::l,y::r =>
    let a:=x::l; let b:=y::r
    let p:=leastQ d (x,y) (a.product b)
    let up:=splice p.1.1 p.1.2 a; let dn:=dropFirst p.1.2 b
    let z:=runQ d k up.1 dn.1
    (z.1,z.2+p.2+up.2+dn.2+5*(a.length+1)*(b.length+1)+7)

theorem runQ_read (d : X→X→ℕ×ℕ) (k : ℕ) (l r : List X) :
    (runQ d k l r).1=run (fun x y => (d x y).1) k l r := by
  induction k generalizing l r with
  | zero => rfl
  | succ k ih =>
    cases l with
    | nil => cases r <;> rfl
    | cons x l =>
      cases r with
      | nil => rfl
      | cons y r => simp only [runQ,run,ih,(splice_read _ _ _).1,(drop_read _ _).1,leastQ_value]

def pickFee (n D : ℕ) := (1+n*n*(2*D+4))+(1+3*n)+(1+3*n)+5*(n+1)*(n+1)+7

theorem runQ_work (d : X→X→ℕ×ℕ) (D n k : ℕ) (l r : List X) (hn : l.length+r.length≤n)
    (hh : ∀u v,(d u v).2≤D) : (runQ d k l r).2≤1+k*pickFee n D := by
  induction k generalizing l r with
  | zero => simp [runQ]
  | succ k ih =>
    cases l with
    | nil => cases r <;> simp [runQ]
    | cons x l =>
      cases r with
      | nil => simp [runQ]
      | cons y r =>
        let a:=x::l; let b:=y::r; let p:=leastQ d (x,y) (a.product b)
        let up:=splice p.1.1 p.1.2 a; let dn:=dropFirst p.1.2 b
        change a.length+b.length≤n at hn
        have ha : a.length≤n := by omega
        have hb : b.length≤n := by omega
        have hmem : p.1.2∈b := by
          have hr : p.1=least (fun u v => (d u v).1) (x,y) (a.product b) := leastQ_value ..
          have h := (least_spec (fun u v => (d u v).1) (x,y) (a.product b)).1
          rw [←hr] at h
          rcases List.mem_cons.mp h with e|e
          · rw [e]; exact List.mem_cons_self ..
          exact (List.mem_product.mp e).2
        have su := splice_read p.1.1 p.1.2 a; have sd := drop_read p.1.2 b
        have ul : up.1.length=a.length+1 := (congrArg List.length su.1).trans (place_perm ..).length_eq
        have dl : dn.1.length=b.length-1 := (congrArg List.length sd.1).trans (List.length_erase_of_mem hmem)
        have bp : 0<b.length := Nat.succ_pos _
        have recur := ih up.1 dn.1 (by omega)
        have cp : p.2≤1+n*n*(2*D+4) := (leastQ_work d _ (a.product b) D hh).trans (by
          change 1+(a ×ˢ b).length*(2*D+4)≤_; rw [List.length_product]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb)) 1)
        have cu : up.2≤1+3*n := su.2.trans (by omega)
        have cd : dn.2≤1+3*n := sd.2.trans (by omega)
        have copies : 5*(a.length+1)*(b.length+1)≤5*(n+1)*(n+1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ ha)) (Nat.succ_le_succ hb)
        change (runQ d k up.1 dn.1).2+p.2+up.2+dn.2+5*(a.length+1)*(b.length+1)+7≤_
        rw [show (k+1)*pickFee n D=k*pickFee n D+pickFee n D from Nat.succ_mul ..]
        change _≤1+(k*pickFee n D+((1+n*n*(2*D+4))+(1+3*n)+(1+3*n)+5*(n+1)*(n+1)+7))
        omega

#print axioms runQ_read
#print axioms runQ_work
end KiwiLean.R412.Routing.Greedy
