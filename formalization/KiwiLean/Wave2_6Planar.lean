module
public import KiwiLean.Wave2_6FamilyUpper
public import KiwiLean.Wave2_6PlanarBound
public import KiwiLean.Wave2_6PlanarWitness

@[expose] public section
namespace KiwiLean.Wave2_6
open Finset

theorem plane_helly_upper : IsHellyBound (@standardLattice 2) 5 7 :=
  hellyBound_of_exposed_midpointBound (fun V X hk hd hm he => plane_contact_bound V X hk hd hm he)

theorem plane_helly_five : IsLeast {t : ℕ | IsHellyBound (@standardLattice 2) 5 t} 7 :=
  ⟨plane_helly_upper, fun _ h => plane_helly_lower h⟩

#print axioms plane_helly_five
end KiwiLean.Wave2_6
