import KiwiLean.R412.SearchForestSerialTape
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
variable {X:Type}
def wireLength : List X→ℕ×ℕ
  | []=>(0,1)
  | _::r=>let v:=wireLength r;(v.1+1,v.2+3)
theorem wireLength_eq (l:List X): (wireLength l).1=l.length ∧ (wireLength l).2=3*l.length+1 := by
  induction l with
  | nil=>simp [wireLength]
  | cons a r ih=>
    change (wireLength r).1+1=r.length+1 ∧ (wireLength r).2+3=3*(r.length+1)+1
    rw [ih.1,ih.2];exact ⟨rfl,by omega⟩
#print axioms wireLength_eq
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
