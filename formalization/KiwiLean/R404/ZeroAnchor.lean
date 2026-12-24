import KiwiLean.R404.Dec23AllMovingStatesFromOneNegative
import KiwiLean.R404.Dec24MovingRawClock

/-! # Crossing zero from one subcritical snapshot

For an ordinary one-colour law obtained as a weak mesh limit, the
opposite colour also has a weak limit. A diagonal choice passes this
property through a second limit of such laws. In particular it suffices
for *one* accumulation law of the dilated negative snapshot to be
invariant under colour exchange. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter MeasureTheory GPSMarks DiskThreshold
open scoped Topology

abbrev Law := ProbabilityMeasure State

theorem path_raw {t : ℝ} (P : NearCriticalSpatialPath t) {R : ℕ → ℝ}
    (rp : ∀ i, 0 < R i) (big : Tendsto R atTop atTop) :
    Tendsto (fun i => ((P.p (R i):ℝ)-1/2)*(R i)^(3/4:ℝ)) atTop (𝓝 t) :=
  (raw_in_linearWindow t).comp (path_linearWindow P R rp big)

theorem fixed_raw (t : ℝ) {R : ℕ → ℝ} (rp : ∀ i, 0 < R i) (big : Tendsto R atTop atTop) :
    Tendsto (fun i => ((nearCriticalProbability t (R i):ℝ)-1/2)*(R i)^(3/4:ℝ)) atTop (𝓝 t) :=
  path_raw ⟨nearCriticalProbability t,fun _ => t,tendsto_const_nhds,
    nearCriticalProbability_eventually_eq t⟩ rp big

theorem mate_limit {t : ℕ → ℝ} {μ : ℕ → Law} {v : Law}
    (states : ∀ k, MovingState (t k) (μ k)) (lim : Tendsto μ atTop (𝓝 v)) :
    Tendsto (fun k => (μ k).map colourMate) atTop (𝓝 (v.map colourMate)) := by
  let : MetricSpace Law := TopologicalSpace.metrizableSpaceMetric Law
  let R (n : ℕ) := (n:ℝ)+1
  have pos (i) : 0 < R i := by unfold R; positivity
  have big : Tendsto R atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  let q (k i : ℕ) := nearCriticalProbability (t k) (R i)
  let law (p : Bias) (i : ℕ) := meshStateLaw (⟨R i,pos i⟩,p)
  let ε (k : ℕ) := 1/((k:ℝ)+1)
  have pick (k : ℕ) : ∃ i : ℕ, k ≤ i ∧ dist (μ k) (law (q k i) i) < ε k ∧
      dist (law (unitInterval.symm (q k i)) i) ((μ k).map colourMate) < ε k := by
    have ep : 0 < ε k := by unfold ε; positivity
    have h := states k R pos big _ (fixed_raw (t k) pos big)
    have h' := moving_opposite (states k) R pos big _ (fixed_raw (-(t k)) pos big)
    obtain ⟨i,ki,down,up,e⟩ := ((eventually_ge_atTop k).and
      (((Metric.tendsto_nhds.mp h) _ ep).and (((Metric.tendsto_nhds.mp h') _ ep).and
        (big.eventually (physical_bias_reversal (t k)))))).exists
    refine ⟨i,ki,by rw [dist_comm]; exact down,?_⟩
    unfold law q
    rwa [e]
  choose n hn low high using pick
  have div := big.comp (tendsto_atTop_mono hn tendsto_id)
  have base : Tendsto (fun k => law (q k (n k)) (n k)) atTop (𝓝 v) :=
    lim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun k => (low k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  let p (k : ℕ) := (⟨siteLaw (q k (n k)),inferInstance⟩ : ProbabilityMeasure Config)
  have flipped := physical_opposite_limit (R ∘ n) (fun k => pos (n k)) div p v base
  have opp : Tendsto (fun k => law (unitInterval.symm (q k (n k))) (n k))
      atTop (𝓝 (v.map colourMate)) := by
    apply flipped.congr
    intro k
    exact flip_mesh_law _ _ _
  exact opp.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun k => (high k).le)
    tendsto_one_div_add_atTop_nhds_zero_nat)

end KiwiLean.R404.Triangular.GPSPlane
