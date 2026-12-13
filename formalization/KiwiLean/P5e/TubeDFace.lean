import KiwiLean.P5e.TubeDLine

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

/-- A fixed positive chance of exiting close to either prescribed face,
conditionally on any successful prefix reaching the compact survivor set.
No independence between the path's survival and endpoint is postulated. -/
theorem landing_lower (hk : Pointed K) (C : Cone.Corridor K v p C₀ μ)
    {w : Ambient d} (hw : w ∈ ({C.x,C.y} : Set (Ambient d))) :
    ∃ c > (0:ℝ), ∀ {r : ℝ≥0}, 0 < r → ∀ {τ : Path d → ℝ≥0∞}, Stop τ →
      ∀ {A : Set (Path d)}, Decided τ A → A ⊆ reach τ v K r C.H →
        c*(world d).real A ≤ (world d).real (A ∩ landing v K r w C.η) := by
  obtain ⟨hy,hz,_⟩ := C.cross w hw
  obtain ⟨b,hb,hb'⟩ := nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hz)
  let e := min (C.η/4) (b/2)
  have he : 0 < e := by
    have hh := C.pos.2.1
    unfold e
    positivity
  have he' : 2*e ≤ C.η/2 := by unfold e; linarith only [min_le_left (C.η/4) (b/2)]
  have he'' : closedBall (w+C.θ • v) (2*e) ⊆ K :=
    (closedBall_subset_closedBall (by unfold e; linarith only [min_le_right (C.η/4) (b/2)])).trans hb'
  obtain ⟨c,hc,hm⟩ := reach_lower hk C hy he
  let D := course (line C.θ v) e
  have hd : MeasurableSet D := course_meas _ _
  have hp : 0 < (standard d : Measure (Piece d)).real D := line_mass _ _ he
  refine ⟨c*(standard d : Measure (Piece d)).real D,mul_pos hc hp,?_⟩
  intro r hr τ ht A ha hs
  let V := A ∩ reach (delay τ r) v K r (closedBall (w-C.θ • v) e)
  have hv : Decided (delay τ r) V := (decided_later ht ha r).inter
    (reach_decided (ht.delay r) hk isClosed_closedBall.measurableSet v r)
  have hh : (world d).real V*(standard d : Measure (Piece d)).real D =
      (world d).real (V ∩ (normWindow r ∘ fresh (delay τ r)) ⁻¹' D) := by
    have hh := restart_window (wiener_spec (High.identityMatrix d)) (ht.delay r) hv hr hd
    rw [measureReal_def,measureReal_def,measureReal_def,← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal hh.symm
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (hm hr ht ha hs) hp.le).trans (hh.le.trans
    (measureReal_mono ?_ (measure_ne_top (world d) _)))
  intro x hx
  exact ⟨hx.1.1,landing_of_line (C := C) hk hr hw he' he'' hx.1.2 hx.2⟩

#print axioms landing_lower

end
end KiwiLean.P5e.TubeD
