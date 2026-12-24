import KiwiLean.S0047.SmallCharLift
import KiwiLean.S0047.RowMultiplicity
namespace KiwiLean.S0047
open OAI.Saxl
noncomputable section

/-- Only indices up to ten are reflected using this table. The result is the
ordinary, true complex square multiplicity on the provided actual tableaux. -/
theorem ordinary_of_small_quick {n:ℕ} {α β:YoungDiagram} (a:Tableau n α) (t:Tableau n β) (hn:n≤10)
    (ok:0<quickRowNumerator n tenChar α.rowLens β.rowLens true+
              quickRowNumerator n tenChar α.rowLens β.rowLens false) : 0<kronecker a a t :=by
  have E (p:Bool):quickRowNumerator n tenChar α.rowLens β.rowLens p=
      (2*n.factorial:ℤ)*signedMultiplicity a t p:=by
    rw [quickRowNumerator_eq]
    exact rowNumerator_eq_signedMultiplicity a t p _ ((smallChar_correct 0).genuine hn a) ((smallChar_correct 0).genuine hn t)
  rw [E,E,←mul_add] at ok
  have h:0<((signedMultiplicity a t true:ℤ)+signedMultiplicity a t false):=
    (mul_pos_iff_of_pos_left (by positivity)).mp ok
  rw [←signedMultiplicity_sum];exact_mod_cast h
#print axioms ordinary_of_small_quick
end
end KiwiLean.S0047
