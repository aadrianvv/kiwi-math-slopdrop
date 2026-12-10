module

public import KiwiLean.Wave2_6AllLower
public import KiwiLean.Wave2_6FamilyUpper
public import KiwiLean.Wave2_6ParitySharp

/-! Exact quantitative Helly numbers for five common lattice points. -/
public section
namespace KiwiLean.Wave2_6

/-- Least size that suffices for every finite convex family with exactly five
common integer points in dimension d, for all d ≥ 4. -/
theorem quantitative_helly_five_of_four_le {d : ℕ} (hd : 4 ≤ d) :
    IsLeast {t : ℕ | IsHellyBound (@standardLattice d) 5 t} (2^(d+1)+5) := by
  refine ⟨hellyBound_of_midpointBound (fun _ _ hx hdis hm =>
    vertex_card_le_sharp hx hm hdis), ?_⟩
  intro t ht
  exact helly_lower_of_four_le hd ht

#print axioms quantitative_helly_five_of_four_le
end KiwiLean.Wave2_6
