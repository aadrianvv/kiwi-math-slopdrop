import KiwiLean.R412.LPStrict

/-! A stable pivot search on the actual stored rows. Frequency tallies
are unary *lists* of at most the number of real perceptron updates,
so neither an equality oracle nor an uncharged big-integer comparison
is hidden inside argmax. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
variable {ι α : Type}
abbrev Marks := List Unit

def marked (eq : ι→ι→Bool×ℕ) (i : ι) : List ι→Marks×ℕ
  | [] => ([],1)
  | j::l => let t := marked eq i l; let e:=eq j i
            (if e.1 then ()::t.1 else t.1,t.2+e.2+3)

def shorter : Marks→Marks→Bool×ℕ
  | [],[] => (false,1)
  | [],_::_ => (true,2)
  | _::_,[] => (false,2)
  | _::s,_::t => let u:=shorter s t; (u.1,u.2+2)

theorem shorter_spec (s t : Marks) :
    ((shorter s t).1=true ↔ s.length<t.length) ∧ (shorter s t).2≤2*s.length+2 := by
  induction s generalizing t with
  | nil => cases t <;> simp [shorter]
  | cons a s ih =>
    cases t with
    | nil => simp [shorter]
    | cons b t =>
      exact ⟨(ih t).1.trans (by simp),(Nat.add_le_add_right (ih t).2 2).trans_eq (by simp; omega)⟩

theorem marked_length (eq : ι→ι→Bool×ℕ) (i : ι) (h : List ι) :
    (marked eq i h).1.length≤h.length := by
  induction h with
  | nil => rfl
  | cons j h ih => rw [marked]; split <;> simp_all; omega

theorem marked_read [DecidableEq ι] (eq : ι→ι→Bool×ℕ)
    (e : ∀j i,(eq j i).1=true ↔ j=i) (i : ι) (h : List ι) :
    (marked eq i h).1.length=h.count i := by
  induction h with
  | nil => rfl
  | cons j l ih =>
    by_cases H : j=i
    · subst j; simp [marked,(e i i).mpr rfl,ih]
    simp [marked,show ¬(eq j i).1=true from fun h => H ((e j i).mp h),List.count_cons_of_ne H,ih]

theorem marked_work (eq : ι→ι→Bool×ℕ) (K : ℕ) (C : ∀j i,(eq j i).2≤K)
    (i : ι) (h : List ι) : (marked eq i h).2≤1+h.length*(K+3) := by
  induction h with
  | nil => simp [marked]
  | cons j l ih =>
    change (marked eq i l).2+(eq j i).2+3≤1+(l.length+1)*(K+3)
    rw [Nat.succ_mul]; have _H:=C j i; omega

def topRow (eq : ι→ι→Bool×ℕ) (hist : List ι) : List (ι×α)→Option ((ι×α)×Marks)×ℕ
  | [] => (none,1)
  | p::l => let t:=topRow eq hist l; let k:=marked eq p.1 hist
            match t.1 with
            | none => (some (p,k.1),t.2+k.2+3)
            | some z => let u:=shorter k.1 z.2
                        (if u.1 then some z else some (p,k.1),t.2+k.2+u.2+4)

theorem topRow_spec [DecidableEq ι] (eq : ι→ι→Bool×ℕ)
    (e : ∀j i,(eq j i).1=true ↔ j=i) (hist : List ι) (ls : List (ι×α)) :
    (topRow eq hist ls).1.map (fun p=>p.1.1)=(ls.map Prod.fst).argmax (fun i=>hist.count i) ∧
    ∀z,(topRow eq hist ls).1=some z → z.1∈ls ∧ z.2.length=hist.count z.1.1 := by
  induction ls with
  | nil => simp [topRow]
  | cons p l ih =>
    let k:=marked eq p.1 hist
    have H : k.1.length=hist.count p.1 := marked_read eq e _ _
    rw [topRow,List.map_cons,List.argmax_cons,←ih.1]
    cases t : (topRow eq hist l).1 with
    | none => simp [H,k]
    | some z =>
      obtain ⟨mem,len⟩:=ih.2 z t
      have test:= (shorter_spec k.1 z.2).1
      rw [H,len] at test
      by_cases h : hist.count p.1<hist.count z.1.1
      · simp [test.mpr h,h,k,mem,len]
      simp [show ¬(shorter k.1 z.2).1=true from fun x=>h (test.mp x),h,k,marked_read eq e]

def pivotBill (R T E : ℕ) := 1+R*((1+T*(E+3))+(2*T+2)+4)

theorem topRow_work (eq : ι→ι→Bool×ℕ) (K : ℕ) (C : ∀j i,(eq j i).2≤K)
    (hist : List ι) (ls : List (ι×α)) : (topRow eq hist ls).2≤pivotBill ls.length hist.length K := by
  induction ls with
  | nil => simp [topRow,pivotBill]
  | cons p l ih =>
    let k:=marked eq p.1 hist
    have W : k.2≤1+hist.length*(K+3) := marked_work eq K C _ _
    have L : k.1.length≤hist.length := marked_length eq _ _
    unfold pivotBill at *; rw [topRow,List.length_cons,Nat.succ_mul]
    cases t : (topRow eq hist l).1 with
    | none =>
      change (topRow eq hist l).2+k.2+3≤_; omega
    | some z =>
      have Q := (shorter_spec k.1 z.2).2
      change (topRow eq hist l).2+k.2+(shorter k.1 z.2).2+4≤_
      omega

#print axioms topRow_spec
#print axioms topRow_work
end KiwiLean.R412.BitWork
