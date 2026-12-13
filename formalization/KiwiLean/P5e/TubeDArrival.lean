import KiwiLean.P5e.TubeDStop
import KiwiLean.P5e.TubeDElbow

namespace KiwiLean.P5e.TubeD
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD Real
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

open _root_.KiwiLean.P5e.Squash Metric

variable {v y z : Ambient d} {K : Set (Ambient d)} {p C₀ : ℝ} {μ : ℝ → Measure (Ambient d)}
    {C : Cone.Corridor K v p C₀ μ} {ε : ℝ}
    {τ : Path d → ℝ≥0∞} {A : Set (Path d)} {r : ℝ≥0} {x : Path d}

theorem safe_route (hz : z ∈ C.H) (hy : y ∈ C.H) (t : ↥unitInterval) :
    closedBall (z + elbow z (-v) y t) C.δ ⊆ Kᶜ := by
  rcases le_total (t:ℝ) (1/2) with ht|ht
  · rw [elbow_first _ _ _ _ ht,smul_neg,← sub_eq_add_neg]
    exact C.route z hz _ ⟨by linarith only [t.property.1],by linarith only [ht]⟩
  · rw [elbow_second _ _ _ _ ht,smul_neg,add_comm,← sub_eq_add_neg,
      show 2*(t:ℝ)-1 = 1-(2-2*(t:ℝ)) by ring]
    exact C.route y hy _ ⟨by linarith only [t.property.2],by linarith only [ht]⟩

theorem reach_of_course (hk : Pointed K) (hr : 0 < r)
    (hx : x ∈ reach τ v K r C.H) (hy : y ∈ C.H)
    (hw : normWindow r (fresh τ x) ∈
      course (elbow (location v r (x (τ x).toNNReal)) (-v) y) (min C.δ ε)) :
    x ∈ reach (delay τ r) v K r (closedBall y ε) := by
  let z := location v r (x (τ x).toNNReal)
  have hz : z ∈ C.H := hx.2
  have ha : τ x < enter v K x := hx.1
  have hb (t : ↥unitInterval) :
      dist (z + toEuclidean d (normWindow r (fresh τ x) t)) (z + elbow z (-v) y t) ≤
        min C.δ ε := by
    rw [dist_eq_norm,add_sub_add_left_eq_sub]
    exact hw t
  constructor
  · change delay τ r x < enter v K x
    by_contra! hle
    obtain ⟨he,t,ht⟩ := crossing_window hr ha hle
    have hh := location_hit hk r he
    rw [ht] at hh
    exact safe_route (C := C) hz hy t (mem_closedBall.mpr ((hb t).trans
      (min_le_left _ _))) hh
  · change location v r (x (delay τ r x).toNNReal) ∈ closedBall y ε
    rw [later_location (ne_top_of_lt ha)]
    have hh := hb 1
    rw [elbow_one] at hh
    exact mem_closedBall.mpr (hh.trans (min_le_right _ _))

/-- The tube choice is allowed to depend on the scaled position at
an arbitrary successful prefix stop. The bound is uniform in the scale. -/
theorem reach_lower (hk : Pointed K) (C : Cone.Corridor K v p C₀ μ)
    (hy : y ∈ C.H) (he : 0 < ε) :
    ∃ c > (0:ℝ), ∀ {r : ℝ≥0}, 0 < r → ∀ {τ : Path d → ℝ≥0∞}, Stop τ →
      ∀ {A : Set (Path d)}, Decided τ A → A ⊆ reach τ v K r C.H →
        c*(world d).real A ≤ (world d).real (A ∩ reach (delay τ r) v K r (closedBall y ε)) := by
  have hd := C.pos.2.2.1
  obtain ⟨c,hc,hm⟩ := elbow_support C.compact (-v) y (lt_min hd he)
  refine ⟨c,hc,?_⟩
  intro r hr τ ht A ha hs
  let G (z : VectorD d) := course (elbow (location v r z) (-v) y) (min C.δ ε)
  have hg : MeasurableSet {z : VectorD d × Piece d | z.2 ∈ G z.1} :=
    course_graph (g := fun z => elbow (location v r z) (-v) y)
      (elbow_continuous (continuous_location v r) (-v) y) _
  have hb := restart_lower (G := G) (p := c) (wiener_spec (High.identityMatrix d))
    ht ha hr hg (fun x hx => hm _ (hs hx).2)
  refine hb.trans (measureReal_mono ?_ (measure_ne_top (world d) _))
  exact fun _ hx => ⟨hx.1,reach_of_course hk hr (hs hx.1) hy hx.2⟩

#print axioms reach_lower

end
end KiwiLean.P5e.TubeD
