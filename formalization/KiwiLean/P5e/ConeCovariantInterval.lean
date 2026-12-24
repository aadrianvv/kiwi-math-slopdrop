import KiwiLean.P5e.ConeNonzero
import KiwiLean.P5e.ConeInterval

/-! The cone order remains the original one in the conclusion. The
exit exponent in the hypothesis belongs to the whitened cone and
the whitened shift, with the standard Brownian covariance. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory Filter KiwiLean.P5d KiwiLean.P5e.Squash KiwiLean.P5e.RestartD
noncomputable section

variable {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {K : Set (Euclid d)} {v : Euclid d} {p a lam : ℝ}

theorem covariant_interval (hd : 2 ≤ d) (hs : S.PosDef) (hk : Pointed K)
    (hv : v ∈ interior K) (hp : 0 < p) (hp' : p ≤ 1)
    (he : Cone.ExitPower p (fun t ↦ (Law (standard d)).real
      (survives (toEuclidean d) (whiten S v) (whiteCone S K) t))) :
    p/2 < exponent ((toEuclidean d) ⁻¹' K) (wiener S) ∧
      exponent ((toEuclidean d) ⁻¹' K) (wiener S) < 1/2 := by
  rw [exponent_whiten S hk.closed]
  exact interval_of_exit_power hd (white_pointed hs hk) (white_interior hs hv)
    (whiten_ne_zero hs (ne_zero_of_interior hd hk hv)) hp hp' he

theorem covariant_spectral_interval (hd : 2 ≤ d) (hs : S.PosDef) (hk : Pointed K)
    (hv : v ∈ interior K)
    (hl : 0 < lam) (hu : lam ≤ (d:ℝ)-1) (ha : 0 < a)
    (hexit : Tendsto (fun t ↦ t^(Cone.spectralDegree d lam/2) * (Law (standard d)).real
      (survives (toEuclidean d) (whiten S v) (whiteCone S K) t)) atTop (nhds a)) :
    Cone.spectralDegree d lam/2 < exponent ((toEuclidean d) ⁻¹' K) (wiener S) ∧
      exponent ((toEuclidean d) ⁻¹' K) (wiener S) < 1/2 := by
  rw [exponent_whiten S hk.closed]
  exact interval_of_spectral_limit hd (white_pointed hs hk) (white_interior hs hv)
    (whiten_ne_zero hs (ne_zero_of_interior hd hk hv)) hl hu ha hexit

#print axioms covariant_interval
#print axioms covariant_spectral_interval
end
end KiwiLean.P5e.KOrder