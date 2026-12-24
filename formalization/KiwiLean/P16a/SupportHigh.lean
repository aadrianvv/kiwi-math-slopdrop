module

public import KiwiLean.P16a.SupportHighCore
public import KiwiLean.P16a.Direct

/-! Exact-size upper bounds for the high-excess range. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Filter
open scoped Nat.Prime

theorem pair_thinning : PairThinning :=
  PairThinning.of_direct (fun hθ hη hb hb' he ↦ direct hθ hη hb hb' he)

/-- For an arbitrary target family size, a polynomial surplus in a
smaller subfamily suffices for the prescribed-size upper estimate. -/
theorem eventually_upper_from_small {t : ℕ → ℕ} {a b : ℝ} (ha : 0 < a) (ha' : a < 1/2)
    (hb : 0 < b) (hb' : b < 1)
    (hsmall : ∀ᶠ n : ℕ in atTop, ∀ A ⊆ Icc 1 n, A.card = π n + t n →
      ∃ X ⊆ A, (X.biUnion Nat.primeFactors).card + π ⌊(n:ℝ)^a⌋₊ < X.card ∧
        X.card ≤ ⌊(n:ℝ)^b⌋₊) :
    ∀ᶠ n in atTop, f (π n + t n) n ≤ ⌊(n:ℝ)^b⌋₊ :=
  (pair_thinning.forces_of_small ha ha' hb hb' hsmall).mono fun _ h ↦ f_le h

/-- The upper bound with exponent D(θ) for excess t = n^(θ+o(1)),
including the endpoint θ = 1. -/
theorem high_excess_upper {θ b : ℝ} {t : ℕ → ℕ} (ht : Growth t θ)
    (ha : 1/2 < θ) (hz : θ ≤ 1) (hb : D θ < b) :
    ∀ᶠ n in atTop, f (π n + t n) n ≤ ⌊(n:ℝ)^b⌋₊ :=
  pair_thinning.upper ht ha hz hb

end KiwiLean.P16a
