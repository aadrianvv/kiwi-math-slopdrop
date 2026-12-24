import KiwiLean.R404.ZeroAnchor

/-! # From one integer-mesh snapshot to all moving tilts, including zero -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter MeasureTheory GPSMarks DiskThreshold
open scoped Topology

theorem moving_zero {t : ℕ → ℝ} {μ : ℕ → Law} {v : Law}
    (neg : ∀ k, t k < 0) (states : ∀ k, MovingState (t k) (μ k))
    (lim : Tendsto μ atTop (𝓝 v)) (dual : v.map colourMate = v) :
    MovingState 0 v := by
  intro R rp big p bias
  let B (s : ℝ) (n : ℕ) := nearCriticalProbability s (R n)
  let L (s : ℝ) (n : ℕ) := meshStateLaw (⟨R n,rp n⟩,B s n)
  have rev := mate_limit states lim
  rw [dual] at rev
  apply OrderedRead.two_scale_squeeze GPSHereditary.included_closed (fun x y => state_law_antisymm x y)
    (fun k => L (t k)) (fun k => L (-t k)) _ μ (fun k => (μ k).map colourMate) v lim rev
    (fun k => states k _ rp big _ (fixed_raw _ rp big))
    (fun k => moving_opposite (states k) _ rp big _ (fixed_raw _ rp big))
  intro k
  have lo := (fixed_raw (t k) rp big).eventually_lt bias (neg k)
  have hi := bias.eventually_lt (fixed_raw (-(t k)) rp big) (neg_pos.mpr (neg k))
  filter_upwards [lo,hi] with n dn up
  have pos := Real.rpow_pos_of_pos (rp n) (3/4:ℝ)
  exact ⟨state_law_included _ _ ((sub_lt_sub_iff_right (1/2:ℝ)).mp ((mul_lt_mul_iff_left₀ pos).mp dn)).le,
    state_law_included _ _ ((sub_lt_sub_iff_right (1/2:ℝ)).mp ((mul_lt_mul_iff_left₀ pos).mp up)).le⟩

/-- Only one sequence of dilations and one colour-invariant limit are required.
No continuity of the law in the near-critical parameter is assumed. -/
def SelfDualZoom (v : Law) : Prop :=
  ∃ (c : ℕ → Factor) (w : Law), Tendsto (fun n => v.map (dilate (c n))) atTop (𝓝 w) ∧
    w.map colourMate = w

def StaticAnchor : Prop :=
  ∃ (q : ℕ → Bias) (v : Law) (a : ℝ), 0 < a ∧ Tendsto (natBiasLaw q) atTop (𝓝 v) ∧
    Tendsto (fun n : ℕ => ((q n:ℝ)-1/2)*((n+1:ℕ):ℝ)^(3/4:ℝ)) atTop (𝓝 (-a)) ∧ SelfDualZoom v

theorem StaticAnchor.all (A : StaticAnchor) (t : ℝ) : ∃ v, MovingState t v := by
  obtain ⟨q,v,a,ap,base,raw,c,w,lim,dual⟩ := A
  by_cases ht : t = 0
  · subst t
    refine ⟨w,moving_zero (t := fun k => negativeSlope a (c k)) ?_ ?_ lim dual⟩
    · exact fun k => div_neg_of_neg_of_pos (neg_neg_of_pos ap) (Real.rpow_pos_of_pos (c k).property _)
    · exact fun k _ rp big p h => state_at_any_negative_slope ap base raw (c k) rp big p h
  · exact all_nonzero_states_from_one_negative ap base raw t ht

theorem StaticAnchor.spatial (A : StaticAnchor) (t : ℝ) :
    ∃ ν : Law, ∀ H : NearCriticalSpatialPath t, ∀ (R : ℕ → ℝ) (rp : ∀ i, 0 < R i),
      Tendsto R atTop atTop → Tendsto (fun i => meshStateLaw (⟨R i,rp i⟩,H.p (R i))) atTop (𝓝 ν) := by
  obtain ⟨v,hv⟩ := A.all t
  exact ⟨v,fun H R rp big => hv R rp big _ (path_raw H rp big)⟩

#print axioms StaticAnchor.spatial
end KiwiLean.R404.Triangular.GPSPlane
