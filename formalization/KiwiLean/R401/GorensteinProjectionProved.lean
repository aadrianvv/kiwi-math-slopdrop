import KiwiLean.R401.GorensteinProjection
import KiwiLean.R401.ProjectionSimultaneous
import KiwiLean.R401.MacaulaySupplier

/-!
# R401: exact two-entry projection and both simultaneous endpoints

This final entrypoint provides the checked ordinary Macaulay
supplier to the original-field projection theorem. Necessity uses
Macaulay over the algebraic closure. Both explicit realizing
families live over K: the tagged colex inverse form for the lower
interval and the Cartesian point inverse form for the upper one.

The output witnesses are actual standard graded Artinian algebras
with the perfect complementary trace pairing. The two endpoints
are expressed by their exact colex shadow minimum and the exact
iterated Macaulay operation.
-/

namespace KiwiLean.R401.GorensteinProjectionProved

open GorensteinProjection ProjectionSimultaneous PencilNecessity

universe u
variable {K : Type u} [Field K]

/-- Equation (1) with ordinary Macaulay supplied, not a premise. -/
theorem exact_two_entry_projection {d i j n s : ℕ}
    (char : GoodCharacteristic K d)
    (iPos : 0 < i) (before : i < j) (half : 2*j ≤ d) (nPos : 0 < n) :
    Nonempty (ProjectionWitness K d i j n s) ↔ colexLower d i j n ≤ s ∧ s ≤ colexUpper i j n :=
  GorensteinProjection.exact_two_entry_projection
    (MacaulaySupplier.ordinary_macaulay_hilbert_growth (AlgebraicClosure K)) char iPos before half nPos

/-- The strengthened version of (1) retaining an actual finite
polynomial alphabet and its nonzero apolar top form. -/
theorem exact_two_entry_apolar_projection {d i j n s : ℕ}
    (char : GoodCharacteristic K d)
    (iPos : 0 < i) (before : i < j) (half : 2*j ≤ d) (nPos : 0 < n) :
    Nonempty (ApolarWitness K d i j n s) ↔ colexLower d i j n ≤ s ∧ s ≤ colexUpper i j n :=
  GorensteinProjection.exact_two_entry_apolar_projection
    (MacaulaySupplier.ordinary_macaulay_hilbert_growth (AlgebraicClosure K)) char iPos before half nPos

/-- The original characteristic-zero clause. -/
theorem exact_two_entry_projection_charZero [CharZero K] {d i j n s : ℕ}
    (iPos : 0 < i) (before : i < j) (half : 2*j ≤ d) (nPos : 0 < n) :
    Nonempty (ProjectionWitness K d i j n s) ↔ colexLower d i j n ≤ s ∧ s ≤ colexUpper i j n :=
  exact_two_entry_projection (goodCharacteristic_zero d) iPos before half nPos

/-- The original clause in characteristic strictly greater than the
socle degree; the original field may be finite. -/
theorem exact_two_entry_projection_largeCharacteristic {p d i j n s : ℕ} [CharP K p]
    (large : d < p) (iPos : 0 < i) (before : i < j) (half : 2*j ≤ d) (nPos : 0 < n) :
    Nonempty (ProjectionWitness K d i j n s) ↔ colexLower d i j n ≤ s ∧ s ≤ colexUpper i j n :=
  exact_two_entry_projection (goodCharacteristic_large large) iPos before half nPos

/-- One algebra attains all lower endpoints, and one algebra all
upper endpoints, for the same i, d and n. -/
theorem simultaneous_endpoint_algebras {d i n : ℕ}
    (char : GoodCharacteristic K d) (iPos : 0 < i) (nontrivialRange : 2*(i+1) ≤ d) (nPos : 0 < n) :
    Nonempty (ProfileWitness K d i n (fun j => colexLower d i j n)) ∧
      Nonempty (ProfileWitness K d i n (fun j => colexUpper i j n)) :=
  ⟨simultaneous_exact_lower char.scalar_nonzero iPos nontrivialRange nPos,
    simultaneous_exact_upper char.scalar_nonzero iPos nontrivialRange nPos⟩

end KiwiLean.R401.GorensteinProjectionProved
