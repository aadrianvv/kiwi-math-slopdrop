import KiwiLean.R412.SearchStaticLog
import Mathlib.Logic.Equiv.Fin.Basic
/-! Paid Sum/Fin boundary of the emitted frame. Arithmetic is charged
on actual input registers even when the ordinal is split off to the
fresh host part; no search through all subsets or outputs. -/
set_option autoImplicit false
set_option maxHeartbeats 230000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
def fuseName (n z:ℕ):Fin n ⊕ Fin z→Fin (n+z)×ℕ
  | .inl i=>(i.castAdd z,i.val+3)
  | .inr i=>
    let a:=unaryAdd n i.val
    (⟨a.1,by rw [(unaryAdd_val ..).1];exact Nat.add_lt_add_left i.isLt n⟩,a.2+i.val+4)
def splitName (n z:ℕ) (u:Fin (n+z)):(Fin n⊕Fin z)×ℕ := by
  let c:=unaryLE n u.val
  if e:c.1=true then
    let a:=unarySub u.val n
    have H:n≤u.val:=of_decide_eq_true ((unaryLE_val ..).1.symm.trans e)
    have Q:a.1<z:=by rw [(unarySub_val ..).1];have K:=u.isLt;omega
    exact (.inr ⟨a.1,Q⟩,c.2+a.2+u.val+5)
  else
    have H:u.val<n:=by
      apply lt_of_not_ge;intro E
      exact e ((unaryLE_val ..).1.trans (decide_eq_true E))
    exact (.inl ⟨u.val,H⟩,c.2+u.val+4)
theorem fuseName_read (n z:ℕ) (i:Fin n⊕Fin z):
    (fuseName n z i).1=finSumFinEquiv i ∧ (fuseName n z i).2≤2*n+z+n+6 := by
  cases i with
  | inl a=>exact ⟨rfl,by change a.val+3≤_;have A:=a.isLt;omega⟩
  | inr b=>
    refine ⟨Fin.ext (unaryAdd_val ..).1,?_⟩
    change (unaryAdd n _).2+b.val+4≤_
    rw [(unaryAdd_val ..).2];have B:=b.isLt;omega
theorem splitName_read (n z:ℕ) (i:Fin (n+z)):
    (splitName n z i).1=finSumFinEquiv.symm i ∧ (splitName n z i).2≤5*n+z+9 := by
  apply And.intro
  · apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    unfold splitName
    dsimp only
    split
    · apply Fin.ext
      change n+(unarySub i.val n).1=i.val
      rw [(unarySub_val ..).1];have H:= (unaryLE_val n i.val).1
      rename_i e; rw [H] at e; exact Nat.add_sub_of_le (of_decide_eq_true e)
    · rfl
  · unfold splitName
    dsimp only
    have A:=(unaryLE_val n i.val).2;have B:=(unarySub_val i.val n).2;have C:=i.isLt
    split <;> dsimp only <;> omega
#print axioms fuseName_read
#print axioms splitName_read
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
