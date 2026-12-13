import KiwiLean.P5e.KDurationCap

namespace KiwiLean.P5e.KBonus
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD TubeD _root_.KiwiLean.P5e.Squash
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

/-- A sharp survival law and its compact corridor yield a genuine
positive gain over the greedy exponent, on the original Wiener path. -/
theorem strict_growth {v : Ambient d} {K : Set (Ambient d)} {p : ℝ}
    (hk : Pointed K) (hv : v ∈ K) (hn : v ≠ 0) (hp : 0 < p) (hp' : p ≤ 1)
    (he : Cone.ExitPower p (fun t => (world d).real (survives (toEuclidean d) v K t)))
    (hc : ∀ C₀ : ℝ, 0 ≤ C₀ → Nonempty (Cone.Corridor K v p C₀ (weighted v K))) :
    ∃ ε > (0:ℝ), KOrder.GrowthWitness ((toEuclidean d) ⁻¹' K)
      ((EuclideanSpace.equiv (Fin d) ℝ) v) (standard d) p ε := by
  let Q : Direction d := ⟨K,v,hk,hv,hn⟩
  have hg : Greedy Q p := cone_marks (wiener_spec (High.identityMatrix d))
    (toEuclidean d) v hk.closed hp he
  obtain ⟨⟨C₀,hC,hcap⟩,A,hA,hT⟩ := cap_and_horizon hg hp hp'
  obtain ⟨C⟩ := hc C₀ hC
  exact growth hg hp hC hcap C hA hT

#print axioms strict_growth

end
end KiwiLean.P5e.KBonus
