import KiwiLean.P5e.TubeDArrival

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

def line (a : ℝ) (v : Ambient d) (t : ↥unitInterval) := (2*a*(t:ℝ)) • v

theorem line_mass (a : ℝ) (v : Ambient d) (he : 0 < ε) :
    0 < (standard d : Measure (Piece d)).real (course (line a v) ε) := by
  obtain ⟨c,hc,hm⟩ := euclidean_support d (show 0 ≤ |2*a| * ‖v‖ by positivity) he
  refine hc.trans_le (hm (line a v) (by simp [line]) (fun t u => ?_))
  rw [line,line,← sub_smul,norm_smul,Real.norm_eq_abs,← mul_sub,abs_mul,
    Subtype.dist_eq,Real.dist_eq]
  exact le_of_eq (by ring)

def landing (v : Ambient d) (K : Set (Ambient d)) (r : ℝ≥0) (w : Ambient d) (η : ℝ) :=
  {x : Path d | enter v K x ≠ ∞ ∧
    location v r (x (enter v K x).toNNReal) ∈ closedBall w η}

theorem landing_decided (hk : Pointed K) (v w : Ambient d) (r : ℝ≥0) (η : ℝ) :
    Decided (enter v K) (landing v K r w η) := by
  have ht := hit_stop (target_closed (toEuclidean d) v hk.closed)
  exact ht.decided_finite.test (g := fun x => x (enter v K x).toNNReal)
    (S := location v r ⁻¹' closedBall w η) (legal_position ht)
    ((show IsClosed (closedBall w η) from isClosed_closedBall).measurableSet.preimage
      (continuous_location v r).measurable)

theorem line_error {w : Ambient d} {a : ℝ} {f : Piece d}
    (hz : z ∈ closedBall (w-a • v) ε) (hf : f ∈ course (line a v) ε)
    (t : ↥unitInterval) :
    z + toEuclidean d (f t) ∈ closedBall (w + (2*a*(t:ℝ)-a) • v) (2*ε) := by
  have he : z + toEuclidean d (f t) - (w + (2*a*(t:ℝ)-a) • v) =
      (z-(w-a • v)) + (toEuclidean d (f t)-line a v t) := by
    rw [line,sub_smul]
    abel
  rw [mem_closedBall,dist_eq_norm,he,two_mul]
  rw [mem_closedBall,dist_eq_norm] at hz
  exact (norm_add_le _ _).trans (add_le_add hz (hf t))

theorem landing_of_line {w : Ambient d} (hk : Pointed K) (hr : 0 < r)
    (hw : w ∈ ({C.x,C.y} : Set (Ambient d)))
    (hs : 2*ε ≤ C.η/2) (hb : closedBall (w+C.θ • v) (2*ε) ⊆ K)
    (hx : x ∈ reach τ v K r (closedBall (w-C.θ • v) ε))
    (hf : normWindow r (fresh τ x) ∈ course (line C.θ v) ε) :
    x ∈ landing v K r w C.η := by
  have ha : τ x < enter v K x := hx.1
  have hg (t : ↥unitInterval) := line_error
    (z := location v r (x (τ x).toNNReal)) (w := w) (a := C.θ) (v := v) hx.2 hf t
  have hl : enter v K x ≤ delay τ r x := by
    have hu := hg 1
    rw [show 2*C.θ*((1:↥unitInterval):ℝ)-C.θ = C.θ by
          change 2*C.θ*1-C.θ = C.θ
          ring,← later_location (ne_top_of_lt ha)] at hu
    have hh := location_le (x := x) (s := (delay τ r x).toNNReal) hk hr (hb hu)
    have hd : delay τ r x ≠ ∞ := by
      rw [later_time (ne_top_of_lt ha)]
      exact ENNReal.coe_ne_top
    rwa [ENNReal.coe_toNNReal hd] at hh
  obtain ⟨he,t,ht⟩ := crossing_window hr ha hl
  refine ⟨he,?_⟩
  rw [ht]
  have hθ := C.pos.2.2.2.1
  have hh : 2*C.θ*(t:ℝ)-C.θ ∈ Icc (-C.θ) C.θ :=
    ⟨by nlinarith only [hθ,t.property.1],by nlinarith only [hθ,t.property.2]⟩
  exact (C.cross w hw).2.2 _ hh (closedBall_subset_closedBall hs (hg t))

#print axioms landing_of_line

end
end KiwiLean.P5e.TubeD
