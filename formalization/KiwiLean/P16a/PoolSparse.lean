module

public import KiwiLean.P16a.Pool
public import KiwiLean.P16a.Random

/-! A finite lower bound obtained by sampling a uniform family without replacement. -/

@[expose] public section
namespace KiwiLean.P16a
open scoped Nat.Prime

theorem f_lower_sparse {N U L t r n : ℕ} (hN : N ≤ π U) (hr : 3 ≤ r) (hrN : r ≤ N)
    (hm : N+t ≤ N.choose r) (hsize : 32 * (N+t) * L^(r-2) ≤ N^(r-1))
    (hn : U^r ≤ n) (ht : 0 < t) : L + 1 ≤ f (π n + t) n := by
  obtain ⟨P,hP,hc⟩ := exists_prime_pool hN
  obtain ⟨A,hi,ha,hcard,hsmall⟩ := exists_sparse (P := P) (m := N+t) (L := L) hr
    (by rwa [hc]) (by rwa [hc]) (by rwa [hc])
  exact f_lower_uniform hP A ha hcard hi hsmall (by rw [hc]) hn hr ht

end KiwiLean.P16a
