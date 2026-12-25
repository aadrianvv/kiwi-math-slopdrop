module

public import KiwiLean.Wave41_4Certificate

@[expose] public section

namespace KiwiLean.Wave41_4

open Relation

theorem wave41_4_ranked_closure {n : ℕ} {a : Fin n → ℕ → Prop} (hy : Young a)
    {p : Fin n → ℕ} (hp : Function.Injective p) (hpa : OnBoard a p) :
    ∃! z, ReflTransGen (Move a) p z ∧ Terminal a z := by
  exact stankova_confluence hy hp hpa

#print axioms small_certificate
#print axioms stankova_confluence
#print axioms wave41_4_ranked_closure

end KiwiLean.Wave41_4
