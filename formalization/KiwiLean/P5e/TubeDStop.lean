import KiwiLean.P5e.TubeDEuclidean
import KiwiLean.P5e.RestartDIID
import KiwiLean.P5e.AnchorExit

namespace KiwiLean.P5e.TubeD
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD Real
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

open _root_.KiwiLean.P5e.Squash

abbrev world (d : ℕ) := Law (standard d)

abbrev enter (v : Ambient d) (K : Set (Ambient d)) :=
  hit (target (toEuclidean d) v K)

def location (v : Ambient d) (r : ℝ≥0) (z : VectorD d) :=
  (√(r:ℝ))⁻¹ • (toEuclidean d z-v)

def reach (τ : Path d → ℝ≥0∞) (v : Ambient d) (K : Set (Ambient d))
    (r : ℝ≥0) (H : Set (Ambient d)) :=
  {x | τ x < enter v K x} ∩ (fun x => location v r (x (τ x).toNNReal)) ⁻¹' H

variable {τ : Path d → ℝ≥0∞} {A : Set (Path d)} {v : Ambient d} {K H : Set (Ambient d)}
    {r : ℝ≥0} {x : Path d}

theorem continuous_location (v : Ambient d) (r : ℝ≥0) : Continuous (location v r) := by
  unfold location
  fun_prop

theorem reach_decided (ht : Stop τ) (hk : Pointed K) (hH : MeasurableSet H)
    (v : Ambient d) (r : ℝ≥0) : Decided τ (reach τ v K r H) :=
  (Decided.before ht (hit_stop (target_closed (toEuclidean d) v hk.closed))).test
    (g := fun x => x (τ x).toNNReal) (S := location v r ⁻¹' H)
    (legal_position ht) (hH.preimage (continuous_location v r).measurable)

theorem decided_later (ht : Stop τ) (ha : Decided τ A) (r : ℝ≥0) :
    Decided (delay τ r) A := by
  have hh : Known r (univ : Set (Path d)) := ⟨MeasurableSet.univ,fun _ _ _ => Iff.rfl⟩
  have hu := ha.after ht hh.decided
  rw [preimage_univ,inter_univ] at hu
  exact hu

theorem location_hit (hk : Pointed K) (r : ℝ≥0) (hf : enter v K x ≠ ∞) :
    location v r (x (enter v K x).toNNReal) ∈ K :=
  hk.smul _ (by positivity) _ (hit_mem (target_closed (toEuclidean d) v hk.closed) hf)

theorem location_le (hk : Pointed K) (hr : 0 < r) {s : ℝ≥0}
    (hs : location v r (x s) ∈ K) : enter v K x ≤ s := by
  have hr' : 0 < (r : ℝ) := hr
  have hh := hk.smul (√(r:ℝ)) (by positivity) _ hs
  rw [location,smul_inv_smul₀ (by positivity)] at hh
  exact hit_le (F := target (toEuclidean d) v K) (x := x) (t := s) hh

theorem location_window (v : Ambient d) (r : ℝ≥0) (τ : Path d → ℝ≥0∞) (x : Path d)
    (t : ↥unitInterval) :
    location v r (x ((τ x).toNNReal + r*time t)) =
      location v r (x (τ x).toNNReal) + toEuclidean d (normWindow r (fresh τ x) t) := by
  rw [location,location,normWindow_apply,fresh,shift_apply,map_smul,map_sub,← smul_add]
  congr 1
  abel

theorem later_time (hf : τ x ≠ ∞) (r : ℝ≥0) :
    delay τ r x = (↑((τ x).toNNReal+r) : ℝ≥0∞) := by
  rw [delay,ENNReal.coe_add,ENNReal.coe_toNNReal hf]

theorem later_location (hf : τ x ≠ ∞) (v : Ambient d) (r : ℝ≥0) :
    location v r (x (delay τ r x).toNNReal) =
      location v r (x (τ x).toNNReal) + toEuclidean d (normWindow r (fresh τ x) 1) := by
  rw [later_time hf,ENNReal.toNNReal_coe,← location_window,time_one,mul_one]

/-- Every first hit occurring during this restart window can be tested
using the normalized window path; the latter includes both endpoints. -/
theorem crossing_window (hr : 0 < r) (ha : τ x < enter v K x)
    (hl : enter v K x ≤ delay τ r x) :
    enter v K x ≠ ∞ ∧ ∃ t : ↥unitInterval,
      location v r (x (enter v K x).toNNReal) =
        location v r (x (τ x).toNNReal) + toEuclidean d (normWindow r (fresh τ x) t) := by
  have hf := ne_top_of_lt ha
  rw [later_time hf] at hl
  have he := ne_top_of_le_ne_top ENNReal.coe_ne_top hl
  have h₁ : (τ x).toNNReal ≤ (enter v K x).toNNReal := ENNReal.coe_le_coe.mp
    (by rw [ENNReal.coe_toNNReal hf,ENNReal.coe_toNNReal he]; exact ha.le)
  have h₂ : (enter v K x).toNNReal ≤ (τ x).toNNReal + r := ENNReal.coe_le_coe.mp
    (by rw [ENNReal.coe_toNNReal he]; exact hl)
  obtain ⟨t,ht⟩ := Bonus.window_time hr h₁ h₂
  change (τ x).toNNReal + r * time t = (enter v K x).toNNReal at ht
  exact ⟨he,t,by rw [← location_window,ht]⟩

#print axioms crossing_window

end
end KiwiLean.P5e.TubeD
