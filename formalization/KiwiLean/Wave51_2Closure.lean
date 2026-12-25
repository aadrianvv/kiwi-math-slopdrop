import KiwiLean.Wave51_2ForestSingletonLaw

namespace KiwiLean.Wave51_2

open Filter
open scoped Topology

theorem wave51_2_ranked_closure :
    (∀ (h : List ℤ) (m : ℕ), m < h.length → 0 < m → h.sum = -(m : ℤ) →
      (∀ a ∈ h, -1 ≤ a) → ∀ j : ℕ, j < m →
        forestPmf h m j = hypergeomPmf (h.length - 1) (h.count (-1)) (m - 1) j) ∧
    (∀ (φ : ℕ → ℝ), (∀ d, 0 ≤ φ d) → 0 < φ 0 →
      (∀ r : ℝ, 0 < r → ¬ Summable (fun k : ℕ => φ k * r ^ k)) →
      ∀ (m : ℕ), 0 < m → ∀ (N : ℕ → ℕ), Tendsto N atTop atTop →
      (∀ t, 0 < planePartition φ (N t) m) →
        Tendsto (fun t => planeProbability φ (N t) m (fun f =>
          planeLeafCount f = m - 1 ∧ ∃! i : Fin m,
            (planeAt f i).vertexCount ≠ 1 ∧
              (planeAt f i).vertexCount = N t - m + 1)) atTop (𝓝 1)) := by
  constructor
  · intro h m hmn hm hs ha j hj
    exact exact_hypergeometric_singleton_law h m hmn hm hs ha j hj
  · intro φ hnn h0 hz m hm N hN hZ
    exact zeroRadius_plane_forest_vertices φ hnn h0 hz m hm N hN hZ

#print axioms wave51_2_ranked_closure

end KiwiLean.Wave51_2
