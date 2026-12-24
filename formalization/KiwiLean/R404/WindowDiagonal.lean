import KiwiLean.R404.WindowCompactness
import KiwiLean.R404.CompactDiagonal

/-! R404 §5: one simultaneous Arzelà–Ascoli extraction for every
difference order on a countable family of compact volume windows. -/

open Filter Set
open scoped Topology BoundedContinuousFunction

namespace KiwiLean.R404

theorem window_profiles_diagonal (a b : ℕ → ℝ) (ha : ∀ w, 0 ≤ a w)
    (A : ℕ → ℕ → ℝ) (B : ℕ → ℕ → NNReal)
    (M C : ℕ → ℝ) (q : ℕ → ℕ → ℝ) (hM : ∀ i, 0 < M i)
    (vals : ∀ w j i k, ⌊M i*a w⌋₊ ≤ k → k ≤ ⌊M i*b w⌋₊+1 →
      |scaled (M i) (C i) j (q i) k| ≤ A w j)
    (slopes : ∀ w j i k, ⌊M i*a w⌋₊ ≤ k → k ≤ ⌊M i*b w⌋₊ →
      |scaled (M i) (C i) (j+1) (q i) k| ≤ (B w j : ℝ)) :
    ∃ (g : ∀ w, ℕ → Icc (a w) (b w) →ᵇ ℝ) (sub : ℕ → ℕ), StrictMono sub ∧
      ∀ w j, TendstoUniformly
        (fun i (x : Icc (a w) (b w)) =>
          flooredInterpolation (M (sub i)) (C (sub i)) j (q (sub i)) x)
        (g w j) atTop := by
  classical
  have per (p : ℕ × ℕ) : ∃ (F : ℕ → Icc (a p.1) (b p.1) →ᵇ ℝ),
      (∀ i x, F i x = flooredInterpolation (M i) (C i) p.2 (q i) (x : ℝ)) ∧
        IsCompact (closure (range F)) :=
    window_profiles_compact (ha p.1) (B p.1 p.2) p.2 M C q hM (vals p.1 p.2) (slopes p.1 p.2)
  choose P hP hc using per
  obtain ⟨g, sub, strict, -, lim⟩ :=
    compact_diagonal_subseq (fun p => closure (range (P p))) hc
      (fun i p => P p i) (fun i p => subset_closure (mem_range_self i))
  refine ⟨fun w j => g (w,j), sub, strict, ?_⟩
  intro w j
  have h := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (lim (w,j))
  have hseq : (fun i (x : Icc (a w) (b w)) =>
      flooredInterpolation (M (sub i)) (C (sub i)) j (q (sub i)) x) =
        (fun i => (P (w,j) (sub i) : Icc (a w) (b w) → ℝ)) := by
    funext i x
    exact (hP (w,j) (sub i) x).symm
  rw [hseq]
  exact h

#print axioms window_profiles_diagonal

end KiwiLean.R404
