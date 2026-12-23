import KiwiLean.R412.SearchBitProduct
import KiwiLean.R412.SearchForestGrowth
/-! Honest primitive arithmetic for static table seeds. Magnitudes, unlike
dynamic LP pivots, are polynomial here. A deliberately simple unary counter
with one constructor per unit suffices. The materialized output is binary. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork
def unaryAdd : ℕ→ℕ→ℕ×ℕ
  | 0,b => (b,1)
  | a+1,b => let z:=unaryAdd a b;(z.1+1,z.2+2)
theorem unaryAdd_val (a b:ℕ) : (unaryAdd a b).1=a+b ∧ (unaryAdd a b).2=2*a+1 := by
  induction a with
  | zero => simp [unaryAdd]
  | succ a ih => simp only [unaryAdd,ih.1,ih.2];omega
def unaryMul (a:ℕ) : ℕ→ℕ×ℕ
  | 0 => (0,1)
  | b+1 => let z:=unaryMul a b;let q:=unaryAdd a z.1;(q.1,z.2+q.2+3)
theorem unaryMul_val (a b:ℕ) : (unaryMul a b).1=a*b ∧ (unaryMul a b).2=1+b*(2*a+4) := by
  induction b with
  | zero =>simp [unaryMul]
  | succ b ih =>
    simp only [unaryMul,(unaryAdd_val ..).1,(unaryAdd_val ..).2,ih.1,ih.2,Nat.mul_succ,Nat.succ_mul];omega
def unaryPow (a:ℕ) : ℕ→ℕ×ℕ
  | 0 => (1,1)
  | k+1 => let z:=unaryPow a k;let v:=unaryMul a z.1;(v.1,z.2+v.2+3)
theorem unaryPow_val (a i:ℕ) : (unaryPow a i).1=a^i := by
  induction i with
  | zero => rfl
  | succ i ih=>rw [unaryPow,(unaryMul_val ..).1,ih,pow_succ,Nat.mul_comm]
theorem unaryPow_work (a i bound:ℕ) (H : ∀ j : ℕ, j ≤ i → a ^ j ≤ bound) :
    (unaryPow a i).2≤1+i*(bound*(2*a+4)+4) := by
  induction i with
  | zero => simp [unaryPow]
  | succ i ih =>
    have p:=ih (fun j hj=>H _ (Nat.le_succ_of_le hj));have b:=Nat.mul_le_mul_right (2*a+4) (H i (Nat.le_succ _))
    change (unaryPow a i).2+(unaryMul a (unaryPow a i).1).2+3≤_
    rw [(unaryMul_val ..).2,unaryPow_val,Nat.succ_mul i (bound*(2*a+4)+4)];omega
def unaryBits : ℕ→Word×ℕ
  | 0 => ([],1)
  | a+1 => let q:=unaryBits a;let z:=plus q.1 [true];(z.1,q.2+z.2+4)
theorem unaryBits_val (n:ℕ) : value (unaryBits n).1=n := by
  induction n with
  | zero => rfl
  | succ n ih => change value (plus _ _).1=_;rw [plus_value,ih];rfl
theorem unaryBits_bounds (n:ℕ) : (unaryBits n).1.length≤n+1 ∧ (unaryBits n).2≤1+n*(25*(n+3)+4) := by
  induction n with
  | zero=>simp [unaryBits]
  | succ n ih=>
    let q:=unaryBits n;have H:=plus_size q.1 [true];change _=max q.1.length 1+1 ∧ (plus q.1 [true]).2≤25*(q.1.length+1+1) at H
    have V:q.1.length≤n+1:=ih.1;have W:q.2≤1+n*(25*(n+3)+4):=ih.2
    have M:n*(25*(n+3)+4)≤n*(25*(n+1+3)+4):=Nat.mul_le_mul_left _ (by omega)
    rw [Nat.succ_mul];change (plus q.1 [true]).1.length≤_ ∧ q.2+(plus q.1 [true]).2+4≤_;omega
/- Compare by stripping matching constructors; no hidden arithmetic oracle. -/
def unaryLE : ℕ→ℕ→Bool×ℕ
  | 0,_ => (true,1)
  | _+1,0 => (false,1)
  | a+1,b+1 => let z:=unaryLE a b;(z.1,z.2+2)
theorem unaryLE_val (a b:ℕ) : (unaryLE a b).1=decide (a≤b) ∧ (unaryLE a b).2≤2*a+1 := by
  induction a generalizing b with
  | zero => simp [unaryLE]
  | succ a ih =>cases b with
    | zero=>simp [unaryLE]
    | succ b=>simp only [unaryLE,Nat.succ_le_succ_iff,(ih b).1];exact ⟨trivial,by have H:=(ih b).2;omega⟩
#print axioms unaryPow_work
#print axioms unaryBits_val
#print axioms unaryBits_bounds
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
