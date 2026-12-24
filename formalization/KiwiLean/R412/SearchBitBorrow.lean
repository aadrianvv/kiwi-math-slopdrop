import Mathlib.Tactic

/-! Elementary non-modular arithmetic on little-endian Boolean lists.
All reported bit visits count real carry/borrow transitions, not a single
native integer or rational arithmetic operation. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
abbrev Word := List Bool

def value : Word → ℕ
  | [] => 0
  | x::r => x.toNat+2*value r

theorem value_small (a : Word) : value a<2^a.length := by
  induction a with
  | nil => decide
  | cons x r h => cases x <;> simp only [value,List.length_cons,pow_succ,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem head_tail (a : Word) : value a=(a.headD false).toNat+2*value a.tail := by cases a <;> rfl

def digit (a b c : Bool) := (a != b) != c
def nextCarry (a b c : Bool) := (a && b) || (a && c) || (b && c)
def nextBorrow (a b c : Bool) := (!a && b) || (!a && c) || (b && c)

theorem carry_law (a b c : Bool) : (digit a b c).toNat+2*(nextCarry a b c).toNat = a.toNat+b.toNat+c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

theorem borrow_law (a b c : Bool) : (digit a b c).toNat+b.toNat+c.toNat = a.toNat+2*(nextBorrow a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

def ripple (next : Bool → Bool → Bool → Bool) : ℕ → Word → Word → Bool → (Word × Bool) × ℕ
  | 0,_,_,c => (([],c),1)
  | n+1,a,b,c =>
    let x := a.headD false
    let y := b.headD false
    let t := ripple next n a.tail b.tail (next x y c)
    ((digit x y c::t.1.1,t.1.2),t.2+20)

theorem ripple_size (next : Bool → Bool → Bool → Bool) (n : ℕ) (a b : Word) (c : Bool) :
    (ripple next n a b c).1.1.length=n ∧ (ripple next n a b c).2=1+20*n := by
  induction n generalizing a b c with
  | zero => simp [ripple]
  | succ n ih =>
    obtain ⟨hl,hw⟩ := ih a.tail b.tail (next (a.headD false) (b.headD false) c)
    constructor
    · exact congrArg (·+1) hl
    · change (ripple next n a.tail b.tail (next (a.headD false) (b.headD false) c)).2 + 20 = 1+20*(n+1)
      rw [hw]; omega

private theorem tail_fit {a : Word} {k : ℕ} (h : a.length≤k+1) : a.tail.length≤k := by
  cases a with | nil => simp | cons x r => exact Nat.le_of_succ_le_succ h

theorem ripple_plus (n : ℕ) (a b : Word) (c : Bool) (ha : a.length≤n) (hb : b.length≤n) :
    let t := (ripple nextCarry n a b c).1
    value t.1+2^n*t.2.toNat=value a+value b+c.toNat := by
  induction n generalizing a b c with
  | zero =>
    have za : a=[] := List.length_eq_zero_iff.mp (by omega)
    have zb : b=[] := List.length_eq_zero_iff.mp (by omega)
    subst a; subst b; simp [ripple,value]
  | succ n ih =>
    let x := a.headD false; let y := b.headD false
    have H := ih a.tail b.tail (nextCarry x y c) (tail_fit ha) (tail_fit hb)
    have E := carry_law x y c
    dsimp only at H ⊢
    simp only [ripple,value,pow_succ] at ⊢
    rw [head_tail a,head_tail b]
    dsimp only [x,y] at H E
    first | omega | ring_nf at H E ⊢; omega

theorem ripple_minus (n : ℕ) (a b : Word) (c : Bool) (ha : a.length≤n) (hb : b.length≤n) :
    let t := (ripple nextBorrow n a b c).1
    value t.1+value b+c.toNat=value a+2^n*t.2.toNat := by
  induction n generalizing a b c with
  | zero =>
    have za : a=[] := List.length_eq_zero_iff.mp (by omega)
    have zb : b=[] := List.length_eq_zero_iff.mp (by omega)
    subst a; subst b; simp [ripple,value]
  | succ n ih =>
    let x := a.headD false; let y := b.headD false
    have H := ih a.tail b.tail (nextBorrow x y c) (tail_fit ha) (tail_fit hb)
    have E := borrow_law x y c
    dsimp only at H ⊢
    simp only [ripple,value,pow_succ] at ⊢
    rw [head_tail a,head_tail b]
    dsimp only [x,y] at H E
    first | omega | ring_nf at H E ⊢; omega

def subtract (a b : Word) := ripple nextBorrow (max a.length b.length) a b false

theorem subtract_correct (a b : Word) :
    let t := (subtract a b).1
    (t.2=true ↔ value a<value b) ∧ (t.2=false → value t.1=value a-value b) := by
  intro t
  let n := max a.length b.length
  have H := ripple_minus n a b false (le_max_left ..) (le_max_right ..)
  have w : t.1.length=n := (ripple_size nextBorrow n a b false).1
  have B := value_small t.1
  rw [w] at B
  change value t.1+value b+0=value a+2^n*t.2.toNat at H
  cases k : t.2 <;> simp [k] at H ⊢ <;> omega

#print axioms ripple_plus
#print axioms subtract_correct
end KiwiLean.R412.BitWork
