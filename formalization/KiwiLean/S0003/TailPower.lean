import KiwiLean.S0003.TailLayer
import KiwiLean.S0003.TailEnvelope

/-! Continuity of positive and negative moments from upper and lower tail estimates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped ENNReal Topology

namespace Tail

variable {Ω : Type*} [MeasurableSpace Ω]

def part (left : Bool) (x : ℝ) := max (if left then -x else x) 0

def side (left : Bool) (X : Ω → ℝ) (s : ℝ) :=
  if left then {w | X w ≤ -s} else {w | s < X w}

omit [MeasurableSpace Ω] in
lemma side_eq (left : Bool) (X : Ω → ℝ) {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    event left (fun w => part left (X w) ^ p) t = side left X (t ^ p⁻¹) := by
  ext w
  have h : 0 < t ^ p⁻¹ := by positivity
  cases left
  · change t < (max (X w) 0)^p ↔ t ^ p⁻¹ < X w
    rw [← Real.rpow_inv_lt_iff_of_pos ht.le (le_max_right _ _) hp, lt_max_iff]
    simp [h.le.not_gt]
  · change t ≤ (max (-X w) 0)^p ↔ X w ≤ -(t ^ p⁻¹)
    rw [← Real.rpow_inv_le_iff_of_pos ht.le (le_max_right _ _) hp, le_max_iff]
    rw [or_iff_left h.not_ge]
    constructor <;> intro e <;> linarith

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {Q : ι → Measure Ω} [∀ i, IsProbabilityMeasure (Q i)]
  {X : ι → Ω → ℝ}

theorem power_limit (left : Bool) {p b C : ℝ} (hp : 0 < p) (hb : 0 < b)
    (m : ∀ i, Measurable (X i)) {F : ℝ → ℝ}
    (bounds : ∀ᶠ i in l, ∀ s > 0, (Q i).real (side left (X i) s) ≤
      C * exp (-(b*s)) + C * s ^ (-(p*2)))
    (lim : ∀ s > 0, Tendsto (fun i => (Q i).real (side left (X i) s)) l (𝓝 (F s))) :
    (∀ᶠ i in l, Integrable (fun w => part left (X i w) ^ p) (Q i)) ∧
    Tendsto (fun i => ∫ w, part left (X i w) ^ p ∂Q i) l
      (𝓝 (∫ t in Ioi (0:ℝ), F (t ^ p⁻¹))) := by
  obtain ⟨K,hk,H⟩ := power_envelope hp hb C
  have pm (i) : Measurable (fun w => part left (X i w) ^ p) := by
    cases left <;> simp only [part, Bool.false_eq_true, ite_true, ite_false] <;> fun_prop
  refine convergence (Q := Q) pm (fun i w => Real.rpow_nonneg (le_max_right _ _) _) left
    (cap_int hk) ?_ ?_
  · filter_upwards [bounds] with i h t ht
    rw [side_eq left (X i) hp ht]
    exact H t ht _ measureReal_le_one (h _ (by positivity))
  · intro t ht
    simp only [side_eq left _ hp ht]
    exact lim _ (by positivity)

end Tail
end KiwiLean.S0003
