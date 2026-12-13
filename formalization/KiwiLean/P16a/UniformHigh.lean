module

public import KiwiLean.P16a.UniformHighCore
public import KiwiLean.P16a.UniformDirect

/-! The uniform upper estimate above the square-root range. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter Real
open scoped Nat.Prime

/-- Pairing and repeated thinning give a common prescribed witness size
for every family in the high-excess range. -/
theorem uniform_high_upper :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → π n + t < n →
      1/2 + 30 * (log (log n) / log n) ≤ log t / log n →
      log (f (π n+t) n) / log n ≤ D (log t / log n) + 200 * (log (log n) / log n) := by
  filter_upwards [Uniform.high_scale, uniform_direct (ι := Finset ℕ)] with n hs hd
  obtain ⟨hn,hδ,hδ₁,hp⟩ := hs
  exact fun _ ht hk hθ => Uniform.DirectPairs.high_upper hd hn hp hδ hδ₁ ht hk hθ

end KiwiLean.P16a
