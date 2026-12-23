import KiwiLean.R412.SearchBitProduct

/-! Signed arithmetic by inspected signs, real carry/borrow scans and
schoolbook products. No built-in integer addition or multiplication is
used by any of the algorithms below. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

structure Signed where
  minus : Bool
  word : Word

def Signed.read (z : Signed) : ℤ :=
  if z.minus then -(value z.word:ℤ) else (value z.word:ℤ)

def difference (a b : Word) : Signed × ℕ :=
  let v := subtract a b
  let fee := 8*(a.length+b.length+1)
  if v.1.2 then let u := subtract b a; (⟨true,u.1.1⟩,v.2+u.2+fee)
  else (⟨false,v.1.1⟩,v.2+fee)

theorem difference_value (a b : Word) : (difference a b).1.read=(value a:ℤ)-value b := by
  let v := subtract a b
  let u := subtract b a
  have H := subtract_correct a b
  have K := subtract_correct b a
  change (v.1.2=true ↔ _) ∧ (v.1.2=false → _) at H
  change (u.1.2=true ↔ _) ∧ (u.1.2=false → _) at K
  unfold difference; dsimp only; split
  next hl =>
    have hlt : value a<value b := H.1.mp hl
    have e : u.1.2=false := by
      cases hu : u.1.2
      · rfl
      have := K.1.mp hu; omega
    change -(value u.1.1:ℤ)=_
    have h := K.2 e
    change value u.1.1=value b-value a at h
    omega
  next hr =>
    have e : v.1.2=false := by
      cases hv : v.1.2
      · rfl
      exact (hr hv).elim
    have hle : value b≤value a := le_of_not_gt (fun z => hr (H.1.mpr z))
    change (value v.1.1:ℤ)=_
    have h := H.2 e
    change value v.1.1=value a-value b at h
    omega

theorem difference_limits (a b : Word) :
    (difference a b).1.word.length≤max a.length b.length ∧
    (difference a b).2≤65*(a.length+b.length+1) := by
  let n := max a.length b.length
  have A := ripple_size nextBorrow n a b false
  have B := ripple_size nextBorrow (max b.length a.length) b a false
  change (subtract a b).1.1.length=n ∧ (subtract a b).2=1+20*n at A
  change (subtract b a).1.1.length=max b.length a.length ∧
    (subtract b a).2=1+20*(max b.length a.length) at B
  have h : max b.length a.length=n := max_comm ..
  rw [h] at B
  unfold difference; dsimp only; split
  · refine ⟨B.1.le,?_⟩
    change (subtract a b).2+(subtract b a).2+8*(a.length+b.length+1)≤_
    rw [A.2,B.2]; dsimp [n]; omega
  · refine ⟨A.1.le,?_⟩
    change (subtract a b).2+8*(a.length+b.length+1)≤_
    rw [A.2]; dsimp [n]; omega

def addSigned (x y : Signed) : Signed × ℕ :=
  match x.minus,y.minus with
  | false,false => let u := plus x.word y.word; (⟨false,u.1⟩,u.2+3)
  | true,true => let u := plus x.word y.word; (⟨true,u.1⟩,u.2+3)
  | true,false => let u := difference y.word x.word; (u.1,u.2+3)
  | false,true => let u := difference x.word y.word; (u.1,u.2+3)

theorem addSigned_value (x y : Signed) : (addSigned x y).1.read=x.read+y.read := by
  rcases x with ⟨s,a⟩; rcases y with ⟨t,b⟩
  cases s <;> cases t <;> simp only [addSigned]
  · simp [Signed.read,plus_value]
  · rw [difference_value]; simp [Signed.read]; omega
  · rw [difference_value]; simp [Signed.read]; omega
  · simp [Signed.read,plus_value]; omega

theorem addSigned_limits (x y : Signed) :
    (addSigned x y).1.word.length≤max x.word.length y.word.length+1 ∧
    (addSigned x y).2≤70*(x.word.length+y.word.length+1) := by
  rcases x with ⟨s,a⟩; rcases y with ⟨t,b⟩
  have A := plus_size a b; have D := difference_limits a b; have E := difference_limits b a
  cases s <;> cases t <;> simp only [addSigned] <;> constructor <;> omega

def timesSigned (x y : Signed) : Signed × ℕ :=
  let u := times x.word y.word
  (⟨x.minus != y.minus,u.1⟩,u.2+3)

theorem timesSigned_value (x y : Signed) : (timesSigned x y).1.read=x.read*y.read := by
  rcases x with ⟨s,a⟩; rcases y with ⟨t,b⟩
  cases s <;> cases t <;> simp [timesSigned,Signed.read,times_value]

#print axioms addSigned_value
#print axioms addSigned_limits
#print axioms timesSigned_value
end KiwiLean.R412.BitWork
