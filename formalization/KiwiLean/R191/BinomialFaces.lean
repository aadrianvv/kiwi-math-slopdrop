import KiwiLean.R191.FaceRegular
import KiwiLean.R191.BinomialVariance

/-!
# R191 (9) and the binomial upper bound for geometric face counts

The only external comparison in these statements is the wet-part scaling
inequality at the stated sample scale. All deterministic charge,
measurability and general-position inputs are discharged here.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace KiwiLean.R191

variable {d n i : ℕ} {K : Set (Ambient d)} {L : ℝ}

theorem shellChange_hullFaceCount (hK : MeasurableSet K) (hvol : volume K = 1)
    (hn : d+1 ≤ n) (hi : i < d) :
    ShellChange K (hullFaceCount i) n 0 (2^(d+1)) := by
  have he : Module.finrank ℝ (Ambient d) = d := finrank_euclideanSpace_fin
  have h := ae_face_gain_le_shellMass volume hK hvol (n := n) (i := i)
    (by rwa [he]) (by rwa [he])
  simpa only [ShellChange,he,pow_zero,div_one] using h

/-- R191 (9): for every face index, the add-one second moment is bounded
by a dimension-dependent multiple of the wet volume. -/
theorem add_one_face_moment_le (hK : IsCompact K) (hc : Convex ℝ K)
    (hvol : volume K = 1) (hn : 4*d ≤ n) (hi : i < d) (hL : 0 ≤ L)
    (hwet : WetComparison K n L) :
    (∫ z, gain (hullFaceCount i) n z ^ 2
      ∂(volume.restrict K).prod (iid (volume.restrict K) n)) ≤
      4 * shellFactor d * visibleFactor d * L * ((2:ℝ)^(d+1))^2 * wetVolume K (1/n) := by
  simpa only [pow_zero,div_one] using
    add_one_moment_of_shellChange (by omega : 0 < d) hK hc hvol hn hL hwet
      (regular_hullFaceCount i (n+1)) (regular_hullFaceCount i n)
      (shellChange_hullFaceCount hK.measurableSet hvol (by omega) hi)

/-- R191 (1), binomial face upper bound, given (2). The bound is uniform
in the face index i. The sample size n is the sample in the variance itself. -/
theorem binomial_face_variance_le (hK : IsCompact K) (hc : Convex ℝ K)
    (hvol : volume K = 1) (hn : 4*d+1 ≤ n) (hi : i < d) (hL : 0 ≤ L)
    (hwet : WetComparison K n L) :
    variance (sample (hullFaceCount i) n) (iid (volume.restrict K) n) ≤
      binomialFactor d 0 L (2^(d+1)) * n * wetVolume K (1/n) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Nat.cast_succ] at hwet
    simpa only [Nat.cast_succ,pow_zero,one_pow,div_one] using
      binomial_variance_of_shellChange (by omega : 0 < d) hK hc hvol (by omega : 4*d ≤ m)
        hL (by positivity : 0 ≤ (2:ℝ)^(d+1)) hwet
        (regular_hullFaceCount i (m+1)) (regular_hullFaceCount i m)
        (shellChange_hullFaceCount hK.measurableSet hvol (by omega) hi)

#print axioms add_one_face_moment_le
#print axioms binomial_face_variance_le

end KiwiLean.R191
