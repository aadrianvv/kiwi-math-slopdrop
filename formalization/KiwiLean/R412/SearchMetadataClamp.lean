import KiwiLean.R412.SearchStaticNatural
/-! Clipping a possibly unbounded query index to a stored level. The
comparison only walks the bounded cap, not the unbounded natural input. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
def clamp (N j:ℕ) : Fin (N+1)×ℕ :=
  let v:=unaryLE N j
  if e:v.1=true then (⟨N,Nat.lt_succ_self _⟩,v.2+N+5)
  else (⟨j,by
    have H:¬N≤j:=by
      intro hj;apply e;exact (unaryLE_val N j).1.trans (decide_eq_true hj)
    omega⟩,v.2+N+5)
theorem clamp_exact (N j:ℕ): (clamp N j).1.val=min j N ∧ (clamp N j).2≤3*N+6 := by
  have E:=(unaryLE_val N j).1
  have F:=(unaryLE_val N j).2
  unfold clamp;dsimp only
  split
  next h=>
    have H:N≤j:=of_decide_eq_true (E ▸ h)
    exact ⟨(min_eq_right H).symm,by omega⟩
  next h=>
    have H:¬N≤j:=fun hj=>h (E.trans (decide_eq_true hj))
    exact ⟨(min_eq_left (le_of_not_ge H)).symm,by omega⟩
#print axioms clamp_exact
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
