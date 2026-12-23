import KiwiLean.R412.SearchFractionView

/-! Address arithmetic traverses at most the smaller unary index or,
equivalently, that many already allocated list positions. In particular
the stage loop never takes time proportional to the value of an LP
coefficient or to the dyadic random alphabet. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork

def eqAddr : ℕ→ℕ→Bool×ℕ
  | 0,0=>(true,2)
  | 0,_+1=>(false,2)
  | _+1,0=>(false,2)
  | a+1,b+1=>let r:=eqAddr a b; (r.1,r.2+2)

def subAddr : ℕ→ℕ→ℕ×ℕ
  | a,0=>(a,2)
  | 0,_+1=>(0,2)
  | a+1,b+1=>let r:=subAddr a b; (r.1,r.2+2)

theorem eqAddr_read (a b : ℕ) : ((eqAddr a b).1=true ↔ a=b) ∧ (eqAddr a b).2≤2*b+2 := by
  induction a generalizing b with
  | zero=>cases b <;>simp [eqAddr]
  | succ a ih=>
    cases b with
    | zero=>simp [eqAddr]
    | succ b=>
      exact ⟨(ih b).1.trans (by simp),(Nat.add_le_add_right (ih b).2 2).trans_eq (by omega)⟩

theorem subAddr_read (a b : ℕ) : (subAddr a b).1=a-b ∧ (subAddr a b).2≤2*a+2 := by
  induction a generalizing b with
  | zero=>cases b <;>simp [subAddr]
  | succ a ih=>
    cases b with
    | zero=>simp [subAddr]
    | succ b=>
      exact ⟨by simpa only [subAddr,Nat.succ_sub_succ_eq_sub] using (ih b).1,(Nat.add_le_add_right (ih b).2 2).trans_eq (by omega)⟩

#print axioms eqAddr_read
#print axioms subAddr_read
end KiwiLean.R412.BitWork
