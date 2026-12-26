import KiwiLean.S0003.TailWindow
import KiwiLean.S0003.TailPower

/-! From the two fluctuation-window bounds and distributional convergence
to convergence of every fixed positive absolute moment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped ENNReal Topology

namespace Tail

variable {Ω ι : Type*} [MeasurableSpace Ω] {l : Filter ι} [l.IsCountablyGenerated]
  {Q : ι → Measure Ω} [∀ i, IsProbabilityMeasure (Q i)] {X : ι → Ω → ℝ}
  {F : ℝ → ℝ}

omit [l.IsCountablyGenerated] in
lemma right_limit (m : ∀ i, Measurable (X i))
    (lim : ∀ s, Tendsto (fun i => (Q i).real {w | X i w ≤ s}) l (𝓝 (F s))) (s : ℝ) :
    Tendsto (fun i => (Q i).real (side false (X i) s)) l (𝓝 (1 - F s)) := by
  refine ((tendsto_const_nhds (x := (1:ℝ))).sub (lim s)).congr fun i => ?_
  have h : side false (X i) s = {w | X i w ≤ s}ᶜ := by
    ext w
    simp [side]
  rw [h, measureReal_compl (measurableSet_le (m i) measurable_const)]
  simp

def moment (F : ℝ → ℝ) (p : ℝ) :=
  (∫ t in Ioi (0:ℝ), F (-(t ^ p⁻¹))) + ∫ t in Ioi (0:ℝ), 1 - F (t ^ p⁻¹)

theorem absolute_moment {a D C K p : ℝ} {B L : ι → ℝ}
    (hp : 0 < p) (ha : 0 < a) (hd : 0 < D) (hc : 0 ≤ C)
    (m : ∀ i, Measurable (X i))
    (lim : ∀ s, Tendsto (fun i => (Q i).real {w | X i w ≤ s}) l (𝓝 (F s)))
    (hL : ∀ᶠ i in l, 0 < L i) (size : ∀ᶠ i in l, B i ≤ D * L i)
    (nonneg : ∀ᶠ i in l, ∀ᵐ w ∂Q i, -B i ≤ X i w)
    (left : ∀ᶠ i in l, ∀ t > 0, t ≤ B i / 2 →
      (Q i).real {w | X i w ≤ -t} ≤ C * exp (-(a*t)) + K * L i ^ (-(p*2)))
    (right : ∀ᶠ i in l, ∀ t > 0, (Q i).real {w | t < X i w} ≤ C * exp (-(a*t))) :
    (∀ᶠ i in l, Integrable (fun w => |X i w| ^ p) (Q i)) ∧
    Tendsto (fun i => ∫ w, |X i w| ^ p ∂Q i) l (𝓝 (moment F p)) := by
  have neg := power_limit (Q := Q) true (C := max C (K * D ^ (p*2))) hp
    (by positivity : 0 < a/2) m (F := fun s => F (-s))
    (by
      filter_upwards [hL,size,nonneg,left] with i hl h n ht
      exact left_window hd hc hp hl h n ht)
    (fun s _ => lim (-s))
  have pos := power_limit (Q := Q) false (C := C) hp ha m (F := fun s => 1 - F s)
    (by
      filter_upwards [right] with i h t ht
      exact (h t ht).trans (le_add_of_nonneg_right (by positivity)))
    (fun s _ => right_limit m lim s)
  have e (i) : (fun w => |X i w| ^ p) =
      (fun w => part true (X i w) ^ p) + (fun w => part false (X i w) ^ p) := by
    funext w
    rcases le_total 0 (X i w) with h | h
    · simp [part,abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h),
        Real.zero_rpow hp.ne']
    · simp [part,abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h),
        Real.zero_rpow hp.ne']
  constructor
  · filter_upwards [neg.1,pos.1] with i hn hpos
    rw [e i]
    exact hn.add hpos
  · refine (neg.2.add pos.2).congr' ?_
    filter_upwards [neg.1,pos.1] with i hn hpos
    rw [e i]
    exact (integral_add hn hpos).symm

#print axioms absolute_moment

end Tail
end KiwiLean.S0003
