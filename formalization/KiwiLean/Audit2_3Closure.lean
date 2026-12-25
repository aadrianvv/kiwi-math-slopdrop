module

public import KiwiLean.Audit2_3

@[expose] public section

namespace KiwiLean.Audit2_3

theorem audit_2_3_ranked_closure (n : ℕ) [NeZero n] :
    minimumCover n = minimumColorClass n ∧
    minimumCover n = (colorClass n).card ∧
    (minimumCover n : ℤ) = L2 n := by
  exact sextic_minimum_cover n

#print axioms audit_2_3_ranked_closure

end KiwiLean.Audit2_3
