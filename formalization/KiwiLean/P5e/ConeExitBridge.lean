import KiwiLean.P5e.ConeNormalCap
import KiwiLean.P5e.RestartDStandard

/-! Compact reserves for the actual standard Wiener process need
only two-sided survival bounds, not a sharp survival asymptotic. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory ProbabilityTheory Filter KiwiLean.P5e.Squash KiwiLean.P5e.RestartD
noncomputable section

variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d)} {p a : ℝ}

theorem corridor_of_exit_power (hd : 2 ≤ d) (hk : Pointed K)
    (hv : v ∈ interior K) (hn : v ≠ 0) (hp : 0 < p) (hp' : p ≤ 1)
    (he : Cone.ExitPower p (fun t ↦
      (Law (standard d)).real (survives (toEuclidean d) v K t)))
    (C₀ : ℝ) (hC : 0 ≤ C₀) :
    Nonempty (Cone.Corridor K v p C₀ (Cone.killed (Law (standard d))
      (project (toEuclidean d)) v (survives (toEuclidean d) v K))) := by
  obtain ⟨A,hA,hA'⟩ := Cone.last_density (Fin d)
  refine (standardLaw v hk.closed).corridor hk (by simpa using hd) hv hn
    IsGaussian.integrable_id integral_id_stdGaussian ?_ hA hA' hp (by linarith only [hp']) he C₀ hC
  exact (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
    IsGaussian.memLp_two_id

theorem exit_power_of_limit (hk : Pointed K) (hp : 0 < p) (ha : 0 < a)
    (hexit : Tendsto (fun t ↦ t^(p/2) *
      (Law (standard d)).real (survives (toEuclidean d) v K t)) atTop (nhds a)) :
    Cone.ExitPower p (fun t ↦ (Law (standard d)).real (survives (toEuclidean d) v K t)) := by
  let μ := Law (standard d)
  have hs : Antitone (fun t ↦ μ.real (survives (toEuclidean d) v K t)) :=
    fun _ _ ht ↦ measureReal_mono ((standardLaw v hk.closed).nested ht) (measure_ne_top μ _)
  exact Cone.exitPower_of_asymptotic hp ha hs
    (fun t _ ↦ (measureReal_mono (Set.subset_univ (survives (toEuclidean d) v K t))
      (measure_ne_top μ _)).trans_eq probReal_univ) hexit

#print axioms corridor_of_exit_power
#print axioms exit_power_of_limit
end
end KiwiLean.P5e.KOrder