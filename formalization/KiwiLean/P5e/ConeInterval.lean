import KiwiLean.P5e.ConeEuclideanTransport
import KiwiLean.P5e.ConeExitBridge
import KiwiLean.P5e.ConeEuclidean
import KiwiLean.P5e.KAnchorStrict

/-! The strict cone interval on the actual Brownian weak-cell exponent.
The remaining analytic input is an exit law for this same process.
No sharp strict/weak comparison is used, or claimed, in this argument. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory Filter KiwiLean.P5e.Squash KiwiLean.P5e.RestartD
noncomputable section

variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d)} {p a lam : ℝ}

theorem interval_of_exit_power (hd : 2 ≤ d) (hk : Pointed K)
    (hv : v ∈ interior K) (hn : v ≠ 0) (hp : 0 < p) (hp' : p ≤ 1)
    (he : Cone.ExitPower p (fun t ↦
      (Law (standard d)).real (survives (toEuclidean d) v K t))) :
    p/2 < exponent ((toEuclidean d) ⁻¹' K) (standard d) ∧
      exponent ((toEuclidean d) ⁻¹' K) (standard d) < 1/2 := by
  obtain ⟨ε,hε,hg⟩ := KBonus.strict_growth hk (interior_subset hv) hn hp hp' he
    (corridor_of_exit_power hd hk hv hn hp hp' he)
  exact euclidean_interval_of_growth hd hk hv hn hp hε hg

theorem interval_of_spectral_limit (hd : 2 ≤ d) (hk : Pointed K)
    (hv : v ∈ interior K) (hn : v ≠ 0)
    (hl : 0 < lam) (hu : lam ≤ (d:ℝ)-1) (ha : 0 < a)
    (hexit : Tendsto (fun t ↦ t^(Cone.spectralDegree d lam/2) *
      (Law (standard d)).real (survives (toEuclidean d) v K t)) atTop (nhds a)) :
    Cone.spectralDegree d lam/2 < exponent ((toEuclidean d) ⁻¹' K) (standard d) ∧
      exponent ((toEuclidean d) ⁻¹' K) (standard d) < 1/2 := by
  obtain ⟨hp,hp'⟩ := Cone.spectral_range hd hl hu
  exact interval_of_exit_power hd hk hv hn hp hp' (exit_power_of_limit hk hp ha hexit)

#print axioms interval_of_exit_power
#print axioms interval_of_spectral_limit
end
end KiwiLean.P5e.KOrder