import KiwiLean.P5e.TubeWorld
import KiwiLean.P5e.RestartSteering
import KiwiLean.P5e.ConeTarget

namespace KiwiLean.P5e.Tube
open Metric Set KiwiLean.P5d Pieces MeasureTheory Restart
open scoped NNReal ENNReal
noncomputable section

def arrivalStop (a R : ℝ) : Path → ℝ≥0∞ := hit (Wedge.near a R)

def arrival (a R : ℝ) : Set Path := {x | arrivalStop a R x < entrance x}

def position (τ : Path → ℝ≥0∞) (R : ℝ) (x : Path) : Plane :=
  scaledPosition x (τ x).toNNReal R

def steering (τ : Path → ℝ≥0∞) (A : Set Path) (r : ℝ≥0) (R : ℝ)
    (u v : Plane) (e : ℝ) : Set Path :=
  A ∩ (fun x => (position τ R x,normWindow r (fresh τ x))) ⁻¹' elbowTube u v e

theorem position_legal {τ : Path → ℝ≥0∞} (ht : Stop τ) (R : ℝ) :
    Legal τ (position τ R) := by
  let f (z : VectorD 2) : Plane := ((z 0-1)/R,(z 1-1)/R)
  have hc : Continuous f := by unfold f; fun_prop
  have hh := legal_position ht
  change Legal τ (f ∘ fun x => x (τ x).toNNReal)
  exact ⟨hc.measurable.comp hh.1,fun x y hf he => congrArg f (hh.2 x y hf he)⟩

theorem arrival_decided (a R : ℝ) : Decided (arrivalStop a R) (arrival a R) :=
  Decided.before (hit_stop (Wedge.near_closed a R)) entrance_stop

theorem arrival_compact {a R : ℝ} (hR : 0 < R) {x : Path} (hx : x ∈ arrival a R) :
    ‖position (arrivalStop a R) R x‖ ≤ 4 ∧
      min (position (arrivalStop a R) R x).1 (position (arrivalStop a R) R x).2 ≤ -a := by
  obtain ⟨hp,hq⟩ := hit_mem (Wedge.near_closed a R) ((arrival_decided a R).2 x hx).1
  let y := x (arrivalStop a R x).toNNReal
  change ‖axes (y - 1)‖ ≤ 4*R at hp
  change min (y 0-1) (y 1-1) ≤ -a*R at hq
  have hm : |y 0-1| ≤ 4*R ∧ |y 1-1| ≤ 4*R := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hp
    have hu := max_le_iff.mp hp
    exact ⟨hu.1,hu.2⟩
  constructor
  · rw [Prod.norm_def, max_le_iff]
    change |(y 0-1)/R| ≤ 4 ∧ |(y 1-1)/R| ≤ 4
    simpa only [abs_div, abs_of_pos hR, div_le_iff₀ hR] using hm
  · change min ((y 0-1)/R) ((y 1-1)/R) ≤ -a
    rcases min_le_iff.mp hq with h | h
    · exact (min_le_left _ _).trans ((div_le_iff₀ hR).mpr h)
    · exact (min_le_right _ _).trans ((div_le_iff₀ hR).mpr h)

def enterEvent (a R D e : ℝ) (r : ℝ≥0) :=
  steering (arrivalStop a R) (arrival a R) r R (-D,-D) (D,-D) e

theorem enter_event_decided (a R D e : ℝ) (r : ℝ≥0) :
    Decided (delay (arrivalStop a R) r) (enterEvent a R D e r) := by
  have ht := hit_stop (Wedge.near_closed a R)
  exact (arrival_decided a R).steer_window ht (position_legal ht R) (elbowTube_meas _ _ _)

theorem enter_probability (a D e : ℝ) (he : 0 < e) :
    ∃ c > (0:ℝ), ∀ (R : ℝ) (r : ℝ≥0), 0 < R → 0 < r →
      c * (Law (wiener unitCov)).real (arrival a R) ≤
        (Law (wiener unitCov)).real (enterEvent a R D e r) := by
  obtain ⟨c,hc,hs⟩ := elbowTube_support (-D,-D) (D,-D) e 4 he (by norm_num)
  refine ⟨c,hc,fun R r hR hr => ?_⟩
  have ht := hit_stop (Wedge.near_closed a R)
  exact steer_probability (wiener_spec _) ht (arrival_decided a R) hr (position_legal ht R)
    (elbowTube_meas _ _ _) hc.le (fun x hx => hs _ (arrival_compact hR hx).1)

theorem enter_event_geometry {a R D e : ℝ} {r : ℝ≥0}
    (hR : 0 < R) (hr : Real.sqrt (r:ℝ) = R) (hD : a ≤ D) (he : e < a)
    {x : Path} (hx : x ∈ enterEvent a R D e r) :
    let s := (delay (arrivalStop a R) r x).toNNReal
    (s:ℝ≥0∞) < entrance x ∧
      |x s 0 - 1 - D*R| ≤ e*R ∧ |x s 1 - 1 + D*R| ≤ e*R := by
  have hn := ((arrival_decided a R).2 x hx.1).1
  dsimp only
  rw [delay,ENNReal.toNNReal_add hn ENNReal.coe_ne_top,ENNReal.toNNReal_coe]
  have hu : ((arrivalStop a R x).toNNReal : ℝ≥0∞) < entrance x := by
    rw [ENNReal.coe_toNNReal hn]
    exact hx.1
  exact enter_on_shift hu hR hr hD he (arrival_compact hR hx.1).2 hx.2

#print axioms arrival_compact
#print axioms enter_probability
#print axioms enter_event_geometry
end
end KiwiLean.P5e.Tube
