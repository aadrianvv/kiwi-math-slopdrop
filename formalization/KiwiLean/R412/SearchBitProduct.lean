import KiwiLean.R412.SearchBitBorrow

/-! Schoolbook word product, including all carry ripples and output writes. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

theorem value_append (a b : Word) : value (a++b)=value a+2^a.length*value b := by
  induction a with
  | nil => simp [value]
  | cons x r h => simp only [List.cons_append,value,List.length_cons,pow_succ,h]; ring

def plus (a b : Word) :=
  let t := ripple nextCarry (max a.length b.length) a b false
  (t.1.1++[t.1.2],t.2+t.1.1.length+a.length+b.length+3)

theorem plus_value (a b : Word) : value (plus a b).1=value a+value b := by
  let n := max a.length b.length
  let z := ripple nextCarry n a b false
  have F : value z.1.1+2^n*z.1.2.toNat=value a+value b+0 := ripple_plus n a b false (le_max_left ..) (le_max_right ..)
  have E : z.1.1.length=n := (ripple_size ..).1
  change value (z.1.1++[z.1.2])=_
  rw [value_append,E]; simpa only [value,Nat.mul_zero,Nat.add_zero] using F

theorem plus_size (a b : Word) : (plus a b).1.length=max a.length b.length+1 ∧
    (plus a b).2≤25*(a.length+b.length+1) := by
  let n := max a.length b.length
  have E := ripple_size nextCarry n a b false
  simp only [plus,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
  change _ ∧ (ripple nextCarry n a b false).2+(ripple nextCarry n a b false).1.1.length+a.length+b.length+3≤_
  rw [E.1,E.2]; dsimp [n]; omega

def times (a : Word) : Word → Word × ℕ
  | [] => ([],1)
  | x::b => let t := times a b
            let d := false::t.1
            if x then let u := plus a d; (u.1,t.2+u.2+3) else (d,t.2+2)

theorem times_value (a b : Word) : value (times a b).1=value a*value b := by
  induction b with
  | nil => simp [times,value]
  | cons x b h => cases x <;> simp [times,value,h,plus_value] <;> ring

theorem times_size (a b : Word) : (times a b).1.length≤a.length+2*b.length ∧
    (times a b).2≤1+b.length*(100*(a.length+b.length+2)) := by
  induction b with
  | nil => simp [times]
  | cons x b h =>
    let t := times a b
    let d := false::t.1
    have hl : d.length≤a.length+2*b.length+1 := Nat.succ_le_succ h.1
    have hs := (plus_size a d).1
    let B := 100*(a.length+(b.length+1)+2)
    have hnow : t.2≤1+b.length*B := h.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by dsimp only [B]; omega)) _)
    have hh : (plus a d).2+3≤B := by
      apply (Nat.add_le_add_right ((plus_size a d).2.trans (Nat.mul_le_mul_left 25
        (show a.length+d.length+1≤a.length+(a.length+2*b.length+1)+1 by omega))) 3).trans
      dsimp only [B]; omega
    have ext : (b.length+1)*B=b.length*B+B := Nat.succ_mul _ _
    cases x
    · change d.length≤a.length+2*(b.length+1) ∧ t.2+2≤1+(b.length+1)*B
      constructor
      · omega
      rw [ext]
      have hB : 2≤B := by dsimp [B]; omega
      omega
    change (plus a d).1.length≤a.length+2*(b.length+1) ∧ t.2+(plus a d).2+3≤1+(b.length+1)*B
    constructor
    · rw [hs]; have e : max a.length d.length≤a.length+2*b.length+1 := max_le (by omega) hl; omega
    rw [ext]; omega

#print axioms plus_value
#print axioms times_value
#print axioms times_size
end KiwiLean.R412.BitWork
