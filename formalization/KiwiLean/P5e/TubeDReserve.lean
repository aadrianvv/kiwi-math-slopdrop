import KiwiLean.P5e.TubeDFace

namespace KiwiLean.P5e.TubeD
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD Real
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

open _root_.KiwiLean.P5e.Squash Metric

abbrev weighted (v : Ambient d) (K : Set (Ambient d)) :=
  Cone.killed (world d) (project (toEuclidean d)) v (survives (toEuclidean d) v K)

def stamp (r : ℝ≥0) : Path d → ℝ≥0∞ := fun _ => r

def spanTime (D p k : ℝ) := ((D*k^(1/p))^2).toNNReal

/-- The window after surviving through time r ends at exactly 2r. -/
def launched (v : Ambient d) (K : Set (Ambient d)) (r : ℝ≥0) (z : Ambient d) (e : ℝ) :=
  reach (delay (stamp r) r) v K r (closedBall z e)

variable {K H : Set (Ambient d)} {v : Ambient d} {p C₀ : ℝ}

theorem launched_decided (hk : Pointed K) (v : Ambient d) (r : ℝ≥0) (z : Ambient d) (e : ℝ) :
    Decided (delay (stamp r) r) (launched v K r z e) :=
  reach_decided ((const_stop r).delay r) hk isClosed_closedBall.measurableSet v r

theorem reach_mass (hk : Pointed K) (v : Ambient d) (hH : MeasurableSet H)
    {t : ℝ} (ht : 0 < t) :
    (weighted v K t).real H =
      (world d).real (reach (stamp t.toNNReal) v K t.toNNReal H) := by
  have hm := (standardLaw v hk.closed).end_meas ht
  rw [weighted,Cone.killed,map_measureReal_apply hm hH,
    measureReal_restrict_apply (hH.preimage hm),inter_comm]
  have he : Cone.endpoint (project (toEuclidean d)) v t =
      fun x => location v t.toNNReal (x (stamp t.toNNReal x).toNNReal) := by
    funext x
    rw [Cone.endpoint,project,location,stamp,ENNReal.toNNReal_coe,Real.coe_toNNReal t ht.le]
  rw [he]
  rfl

theorem span_pos {D k : ℝ} (hD : 1 ≤ D) (hk : 1 ≤ k) (p : ℝ) :
    0 < spanTime D p k := by
  have hd := zero_lt_one.trans_le hD
  have hk' := zero_lt_one.trans_le hk
  exact Real.toNNReal_pos.mpr (by positivity)

/-- The two O(1/k) inputs, for the first and second groups respectively.
The same face-exit estimate can be used after an inserted random epoch. -/
theorem launch_pair (hk : Pointed K) (C : Cone.Corridor K v p C₀ (weighted v K)) :
    ∃ c > (0:ℝ), ∀ k : ℝ, 1 ≤ k →
      c/k ≤ (world d).real (landing v K (spanTime C.D p k) C.y C.η) ∧
      c/k ≤ (world d).real (launched v K (spanTime C.D p k) C.z C.η) := by
  have he := C.pos.2.1
  have hz : C.z ∈ C.H := C.start (mem_closedBall_self (by positivity))
  obtain ⟨a,ha,ha'⟩ := landing_lower hk C (w := C.y) (by simp)
  obtain ⟨b,hb,hb'⟩ := reach_lower hk C hz he
  have hc := C.pos.1
  refine ⟨min (a*C.c) (b*C.c),by positivity,?_⟩
  intro k hk'
  let r := spanTime C.D p k
  have hr : 0 < r := span_pos C.pos.2.2.2.2 hk' p
  let A := reach (stamp r) v K r C.H
  have hτ : Stop (stamp r : Path d → ℝ≥0∞) := const_stop r
  have hA : Decided (stamp r) A := reach_decided hτ hk C.compact.measurableSet v r
  have hm : C.c/k ≤ (world d).real A := by
    have hh := C.reserve k hk'
    rw [reach_mass hk v C.compact.measurableSet (Real.toNNReal_pos.mp hr)] at hh
    exact hh
  have hkp := zero_lt_one.trans_le hk'
  constructor
  · refine (div_le_div_of_nonneg_right (min_le_left _ _) hkp.le).trans ?_
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hm ha.le).trans
      ((ha' hr hτ hA (Subset.refl _)).trans (measureReal_mono inter_subset_right))
  · refine (div_le_div_of_nonneg_right (min_le_right _ _) hkp.le).trans ?_
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hm hb.le).trans
      ((hb' hr hτ hA (Subset.refl _)).trans (measureReal_mono inter_subset_right))

#print axioms launch_pair

end
end KiwiLean.P5e.TubeD
