import KiwiLean.R411.NodalInterpolation

/-! # The stationary comparison with the actual Chebyshev grid -/
namespace KiwiLean.R411
open Central NearLarge Set

theorem stationary_nodal {n k : ℕ} (hk : 38 ≤ k) (hr : 26 ≤ n-k)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) :
    ∃ f : ℝ → ℝ, Admissible n f ∧
    ∀ Y : ℝ → ℝ, ContDiff ℝ (n-k-1:ℕ) Y → NormalizedLip n k Y → |Y 0| ≤ 1 →
      (∀ u ∈ Icc 0 (2*scale n k), normalizedQ n k u = 0 → |Y u| ≤ |normalizedV n k u|) →
    ∀ t ∈ Icc (cutoffTime n k) (scale n k), 0 < t → HasDerivAt Y 0 t →
      |Y t| < endpointRatio n k f := by
  obtain ⟨f,hf,hs⟩ := stationary_comparison hk hr range
  have hn : k+1 < n := by omega
  obtain ⟨z,i,hz,hm,hq⟩ := chebyshev_nodes hn
  refine ⟨f,hf,?_⟩
  intro Y hd hl ha hv t ht h0 hy
  have hnode (j) : |Y (z j)| ≤ |normalizedV n k (z j)| :=
    hv _ ⟨(hz.pos j).le,hz.upper j⟩ (by rw [← hq,node_Q_zero hz.pos])
  obtain ⟨hnear,hcentral⟩ := nodal_interpolation hn hz hm hq hd hl hnode
  exact hs z i hz Y t h0 ht.2 hy (fun hu => ⟨ht.1,hnear t h0 hu⟩)
    (fun _ => hcentral ha t h0 (by linarith [ht.2]))

#print axioms stationary_nodal
end KiwiLean.R411
