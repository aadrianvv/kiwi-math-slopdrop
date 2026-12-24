import KiwiLean.R404.GuardContinuity

/-! # A microscopic test for the symmetry needed at zero tilt

The only comparison between opposite colours is on the integer lattice
under common uniform labels. The mesh index may be chosen as large as
needed for each tilt. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter MeasureTheory GPSMarks
open scoped ENNReal Topology

def meshRadius (n : ℕ) := (n:ℝ)+1

theorem mesh_pos (n : ℕ) : 0 < meshRadius n := by unfold meshRadius; positivity

theorem mesh_big : Tendsto meshRadius atTop atTop :=
  tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

def nearState (t : ℝ) (i : ℕ) :=
  meshStateLaw (⟨meshRadius i,mesh_pos i⟩,nearCriticalProbability t (meshRadius i))

def gapEvent (g : TestPair) (t : ℝ) (i : ℕ) :=
  mismatch g (meshRadius i) (mesh_pos i)
    (nearCriticalProbability (-t) (meshRadius i)) (nearCriticalProbability t (meshRadius i))

def GuardStability : Prop :=
  ∀ (g : TestPair) (s : ℕ → ℝ), (∀ n, 0 < s n) → Tendsto s atTop (𝓝 0) →
    ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
      Tendsto (fun k => markLaw (gapEvent g (s k) (n k))) atTop (𝓝 0)

theorem GuardStability.dual (h : GuardStability) {s : ℕ → ℝ} (pos : ∀ i, 0 < s i)
    (small : Tendsto s atTop (𝓝 0)) {μ : ℕ → Law} {v : Law}
    (states : ∀ k, MovingState (-(s k)) (μ k)) (lim : Tendsto μ atTop (𝓝 v)) :
    v.map colourMate = v := by
  let : MetricSpace Law := TopologicalSpace.metrizableSpaceMetric Law
  let ε (k : ℕ) := 1/((k:ℝ)+1)
  have pick (k : ℕ) : ∃ i : ℕ, k ≤ i ∧ dist (μ k) (nearState (-(s k)) i) < ε k ∧
      dist ((μ k).map colourMate) (nearState (s k) i) < ε k := by
    have ep : 0 < ε k := by unfold ε; positivity
    have a := states k _ mesh_pos mesh_big _ (fixed_raw _ mesh_pos mesh_big)
    have b := moving_opposite (states k)
    rw [neg_neg] at b
    have c := b _ mesh_pos mesh_big _ (fixed_raw _ mesh_pos mesh_big)
    obtain ⟨i,ki,down,up⟩ := ((eventually_ge_atTop k).and
      (((Metric.tendsto_nhds.mp a) _ ep).and ((Metric.tendsto_nhds.mp c) _ ep))).exists
    exact ⟨i,ki,by rw [dist_comm]; exact down,by rw [dist_comm]; exact up⟩
  choose n hn low high using pick
  have neg : Tendsto (fun k => nearState (-(s k)) (n k)) atTop (𝓝 v) :=
    lim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun k => (low k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have rev : Tendsto (fun k => nearState (s k) (n k)) atTop (𝓝 (v.map colourMate)) :=
    (mate_limit states lim).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun k => (high k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  exact (guard_agreement (fun k => mesh_pos (n k))
    (p := fun k => nearCriticalProbability (-(s k)) (meshRadius (n k)))
    (q := fun k => nearCriticalProbability (s k) (meshRadius (n k))) neg rev
    (fun g => h g s pos small n (tendsto_atTop_mono hn tendsto_id))).symm

theorem GuardStability.zoom (h : GuardStability) {q : ℕ → Bias} {v : Law} {a : ℝ} (ap : 0 < a)
    (base : Tendsto (natBiasLaw q) atTop (𝓝 v))
    (raw : Tendsto (fun n : ℕ => ((q n:ℝ)-1/2)*((n+1:ℕ):ℝ)^(3/4:ℝ)) atTop (𝓝 (-a))) :
    SelfDualZoom v := by
  let s (k : ℕ) := 1/((k:ℝ)+1)
  have pos (k) : 0 < s k := by unfold s; positivity
  choose c hc using fun k => negative_unit_choose a (s k) ap (pos k)
  let μ (k) := v.map (dilate (c k))
  have states (k) : MovingState (-(s k)) (μ k) := by
    rw [← hc]
    exact fun _ rp big p bias => state_at_any_negative_slope ap base raw (c k) rp big p bias
  obtain ⟨w,_,j,ij,lim⟩ := isCompact_univ.tendsto_subseq (fun i => mem_univ (μ i))
  refine ⟨c ∘ j,w,lim,?_⟩
  exact h.dual (fun k => pos (j k)) (tendsto_one_div_add_atTop_nhds_zero_nat.comp ij.tendsto_atTop)
    (fun k => states (j k)) lim

#print axioms GuardStability.zoom
end KiwiLean.R404.Triangular.GPSPlane
