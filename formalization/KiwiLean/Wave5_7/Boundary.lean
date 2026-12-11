import Mathlib.Logic.Relation

namespace KiwiLean.Wave5_7

open Relation

/-- Connectivity gluing for edge pieces. Different pieces can be joined
only at their common interface, and endpoints of interest are on each
interface where they touch an edge. We require no global connectivity
properties of any piece. -/
theorem reachable_of_piece_replacement {V I : Type*}
    (edge : I → V → V → Prop) (interface : I → V → Prop)
    (terminal : V → Prop) (kept : V → V → Prop)
    (startShared : ∀ i j x y z, i ≠ j → edge i x y → edge j y z →
      interface i y ∧ interface j y)
    (terminalIn : ∀ i x y, edge i x y →
      (terminal x → interface i x) ∧ (terminal y → interface i y))
    (replacement : ∀ i x y, interface i x → interface i y →
      ReflTransGen (edge i) x y → ReflTransGen kept x y)
    {a b : V} (ha : terminal a) (hb : terminal b)
    (path : ReflTransGen (fun x y => ∃ i, edge i x y) a b) :
    ReflTransGen kept a b := by
  have inv (v : V) (path : ReflTransGen (fun x y => ∃ i, edge i x y) a v) :
      v = a ∨ ∃ i u p, interface i u ∧ ReflTransGen kept a u ∧
        ReflTransGen (edge i) u v ∧ edge i p v := by
    induction path with
    | refl => exact Or.inl rfl
    | @tail x y h e ih =>
      obtain ⟨j,hj⟩ := e
      rcases ih with rfl | ⟨i,u,p,hI,hau,huv,hFrom⟩
      · exact Or.inr ⟨j,x,x,(terminalIn j x y hj).1 ha,ReflTransGen.refl,
          ReflTransGen.single hj,hj⟩
      · classical
        by_cases he : i = j
        · subst j
          exact Or.inr ⟨i,u,x,hI,hau,huv.tail hj,hj⟩
        · obtain ⟨hi,hjI⟩ := startShared _ _ _ _ _ he hFrom hj
          exact Or.inr ⟨j,x,x,hjI,hau.trans (replacement _ _ _ hI hi huv),
            ReflTransGen.single hj,hj⟩
  rcases inv b path with rfl | ⟨i,u,p,hI,hau,hub,hFrom⟩
  · exact ReflTransGen.refl
  · exact hau.trans (replacement _ _ _ hI ((terminalIn _ _ _ hFrom).2 hb) hub)

#print axioms reachable_of_piece_replacement
end KiwiLean.Wave5_7
