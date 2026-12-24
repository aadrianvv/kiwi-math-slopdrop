import KiwiLean.R191.BinomialFaces
import KiwiLean.R191.VolumeVariance
import KiwiLean.R191.WetComparison

/-!
# R191 (1): binomial upper bounds for arbitrary convex bodies

These are the two upper bounds in the binomial model. Neither a wet
comparison nor a variance estimate is assumed. The common threshold is
4d+1 and both constants depend on d alone.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory

namespace KiwiLean.R191

variable {d n i : ℕ} {K : Set (Ambient d)}

/-- Uniform upper bound for the variance of the number of i-faces. -/
theorem binomial_face_upper_auto (hd : 2 ≤ d) (hK : IsCompact K) (hc : Convex ℝ K)
    (hvol : volume K = 1) (hn : 4*d+1 ≤ n) (hi : i < d) :
    variance (sample (hullFaceCount i) n) (iid (volume.restrict K) n) ≤
      binomialFactor d 0 (wetFactor d) (2^(d+1)) * n * wetVolume K (1/n) := by
  exact binomial_face_variance_le hK hc hvol hn hi (wetFactor_pos d).le
    (wetComparison_auto hd hK hc hvol (by exact_mod_cast (show 1 ≤ n by omega)))

/-- Uniform upper bound for the variance of ambient hull volume. -/
theorem binomial_volume_upper_auto (hd : 2 ≤ d) (hK : IsCompact K) (hc : Convex ℝ K)
    (hvol : volume K = 1) (hn : 4*d+1 ≤ n) :
    variance (sample (hullVolume volume) n) (iid (volume.restrict K) n) ≤
      binomialFactor d 1 (wetFactor d) 1 * (1/n) * wetVolume K (1/n) := by
  cases n with
  | zero => omega
  | succ m =>
    simpa only [Nat.cast_succ] using
      binomial_volume_upper (by omega : 0 < d) hK hc hvol (by omega : 4*d ≤ m)
        (wetFactor_pos d).le (wetComparison_auto hd hK hc hvol (by simp))

#print axioms binomial_face_upper_auto
#print axioms binomial_volume_upper_auto

end KiwiLean.R191
