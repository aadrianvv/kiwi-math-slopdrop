import KiwiLean.P5e.ConeGrowth

/-! Ordinary Euclidean cones are transported via the canonical linear
homeomorphism to the coordinates used by the Brownian path model. -/
namespace KiwiLean.P5e.KOrder
open KiwiLean.P5d KiwiLean.P5e.Squash KiwiLean.P5e.RestartD
noncomputable section

variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d)} {p ε : ℝ}

theorem euclidean_transport (hk : Pointed K) (hv : v ∈ interior K) (hn : v ≠ 0) :
    Pointed ((toEuclidean d) ⁻¹' K) ∧
    (EuclideanSpace.equiv (Fin d) ℝ) v ∈ interior ((toEuclidean d) ⁻¹' K) ∧
    (EuclideanSpace.equiv (Fin d) ℝ) v ≠ 0 := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have he : toEuclidean d (e v) = v := e.symm_apply_apply v
  refine ⟨⟨hk.closed.preimage (toEuclidean d).continuous,?_,?_,?_,?_⟩,?_,?_⟩
  · intro x hx y hy a b ha hb hab
    rw [Set.mem_preimage,map_add,map_smul,map_smul]
    exact hk.convex hx hy ha hb hab
  · rw [Set.mem_preimage,map_zero]
    exact hk.zero
  · intro a ha x hx
    rw [Set.mem_preimage,map_smul]
    exact hk.smul a ha _ hx
  · intro x hx hy
    rw [Set.mem_preimage,map_neg] at hy
    have hz := hk.pointed (toEuclidean d x) hx hy
    exact e.symm.injective (hz.trans (map_zero e.symm).symm)
  · apply interior_maximal (Set.preimage_mono interior_subset)
      (isOpen_interior.preimage (toEuclidean d).continuous)
    rw [Set.mem_preimage,he]
    exact hv
  · exact fun hz ↦ hn (e.injective (hz.trans (map_zero e).symm))

theorem euclidean_interval_of_growth (hd : 2 ≤ d) (hk : Pointed K) (hv : v ∈ interior K)
    (hn : v ≠ 0) (hp : 0 < p) (he : 0 < ε)
    (hg : GrowthWitness ((toEuclidean d) ⁻¹' K) ((EuclideanSpace.equiv (Fin d) ℝ) v)
      (standard d) p ε) :
    p/2 < exponent ((toEuclidean d) ⁻¹' K) (standard d) ∧
      exponent ((toEuclidean d) ⁻¹' K) (standard d) < 1/2 := by
  obtain ⟨hK,hV,hN⟩ := euclidean_transport hk hv hn
  exact cone_interval_of_growth (S := 1) hd Matrix.PosDef.one hK hV hN hp he hg

#print axioms euclidean_interval_of_growth
end
end KiwiLean.P5e.KOrder