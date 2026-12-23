import KiwiLean.S0002.HomogeneousBridge

/-! Concrete integer comparisons for the homogeneous numerator tables.
DRAFT: these kernel reductions have not yet been replayed. If a reduction
exceeds the checking budget, split the multiplication into frozen powers
and term-wise table comparisons rather than use compiler-only evaluation. -/
namespace KiwiLean.S0002.HomogeneousPositive
open DensePolyCertificate HomogeneousInput HomogeneousBridge
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cert0_nonneg : polyNonneg cert0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cert1_nonneg : polyNonneg cert1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cert2_nonneg : polyNonneg cert2 = true := by decide +kernel

theorem terms_valid : valid terms = true := by decide +kernel

theorem three_certificates {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ evalPoly x y cert0 ∧ 0 ≤ evalPoly x y cert1 ∧ 0 ≤ evalPoly x y cert2 :=
  ⟨evalPoly_nonneg hx hy cert0_nonneg, evalPoly_nonneg hx hy cert1_nonneg,
    evalPoly_nonneg hx hy cert2_nonneg⟩
end KiwiLean.S0002.HomogeneousPositive
