import KiwiLean.R199.CrossingEarlyAverage
import KiwiLean.R199.CrossingGamma

/-!
# Sharp envelope on [2a,b]

The sign mean is bounded in absolute value by the reference curve
2 log t − gamma(t), plus half the low-mass square and the triple
correction lam * gamma(t). These last terms are paid for by the
strict savings in the average up to 2a.
-/

namespace KiwiLean.R199.Crossing

open Real MeasureTheory
noncomputable section

def curve (q l t : ℝ) := (2*log t - gamma t) + l*gamma t + q^2/2

theorem curve_mono (q : ℝ) {l : ℝ} (ln : 0 ≤ l) :
    MonotoneOn (curve q l) (Set.Icc (2*a) b) := by
  intro t ht u hu tu
  exact add_le_add_left (add_le_add (model_mono ht hu tu)
    (mul_le_mul_of_nonneg_left (gamma_mono ht hu tu) ln)) _

theorem curve_cont (q l : ℝ) : ContinuousOn (curve q l) (Set.Icc (2*a) b) := by
  have lg : ContinuousOn log (Set.Icc (2*a) b) :=
    continuousOn_id.log fun t ht => ((zero_lt_one.trans one_two_a).trans_le ht.1).ne'
  exact (((continuousOn_const.mul lg).sub gamma_cont).add
    (continuousOn_const.mul gamma_cont)).add continuousOn_const

namespace Sample
variable {h : Sign} {y e : ℝ}

private theorem lower_pair (s : Sample h y e) {t : ℝ} (lo : 2*a ≤ t) (hi : t ≤ b) :
    gamma t - 12*e ≤ I₂ (marks h y) (scale y t)/2 := by
  have est := (abs_le.mp (ref_model s.hy lo hi s.small (by linarith [s.es]))).1
  have refBound := (abs_le.mp ((ref_size s.hy).trans s.small)).2
  have close : mass (ref y) ≤ mass (marks h y) + 2*e := by
    linarith [(abs_le.mp s.cross).1,s.ep]
  have bound : mass (marks h y) + mass (ref y) ≤ 2 := by linarith [s.es,s.size]
  have cmp := I₂_min (marks_sub h y) (by linarith [s.ep] : 0 ≤ 2*e) close (scale y t)
  linarith only [cmp,est,mul_le_mul_of_nonneg_left bound s.ep.le]

private theorem upper_pair (s : Sample h y e) {t : ℝ} (lo : 2*a ≤ t) (hi : t ≤ b) :
    let q := tau (marks h y) y
    I₂ (marks h y) (scale y t)/2 ≤ gamma t + q - q^2/2 + 6*e := by
  have est := (abs_le.mp (ref_model s.hy lo hi s.small (by linarith [s.es]))).2
  have cmp := I₂_max (marks_sub h y) (scale y t)
  dsimp only
  linarith only [est,cmp,mul_le_mul_of_nonneg_left s.size (tau_nonneg (marks h y) y),
    mul_le_mul_of_nonneg_right s.tau_cap s.ep.le]

theorem curve_bound (s : Sample h y e) (qu : tau (marks h y) y ≤ 3/10)
    {t : ℝ} (lo : 2*a ≤ t) (hi : t ≤ b) :
    mag h y t ≤ curve (tau (marks h y) y) (lam (marks h y) y) t + 14*e := by
  let q := tau (marks h y) y
  let l := lam (marks h y) y
  have ln : 0 ≤ l := lam_nonneg _ _
  have lq : l ≤ q := lam_le s.hy _
  have qn := ln.trans lq
  have nn : 0 ≤ 1-l := by unfold q at *;linarith
  have qs : q^2 ≤ 1 := by unfold q at *; nlinarith
  have ⟨_,lower,upper⟩ := s.range t (one_two_a.le.trans lo) (hi.trans b_two.le)
  unfold mag curve
  apply abs_le.mpr
  constructor
  · have triples := I₃_cap (marks_prime h y) (scale_inc s.hy hi)
    have loss := mul_le_mul_of_nonneg_left s.size (sq_nonneg q)
    have cmp := mul_le_mul_of_nonneg_left (s.lower_pair lo hi) nn
    linarith only [lower,triples,loss,cmp,mul_le_mul_of_nonneg_right qs s.ep.le,
      mul_nonneg ln s.ep.le,s.ep]
  · have bound := s.upper_pair lo hi
    dsimp only at bound
    linarith only [upper,bound,gamma_gap lo hi,sq_nonneg (q-1/2),mul_nonneg ln (gamma_nonneg lo),s.ep]

end Sample

end
end KiwiLean.R199.Crossing
