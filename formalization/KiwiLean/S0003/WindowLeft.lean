import KiwiLean.S0003.WindowPairs
import KiwiLean.S0003.Fluctuation

/-! Transfer from the vacancy count to the continuum cover time.
We test the mesh halfway back to the center so the argument also
applies when the infimum of open-ball cover times is unattained. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Real MeasureTheory
namespace Tail

variable {α Ω M : Type*} [PseudoMetricSpace M] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ → M}
  {a r A t : ℝ} {d : ℕ}

theorem left_of_pairs (strict : Bool) (ha : 0 < a) (ht : 0 < t)
    (finite : ∀ᵐ w ∂P, (times X r strict w).Nonempty)
    {s : Finset α} (z : α → M) {V : α → Set Ω}
    (vac : ∀ i, V i = vacancy X ((center d A r - t/2) / a) r (z i))
    (h : ∀ i, MeasurableSet (V i))
    (near : α → α → Prop) [DecidableRel near] {C δ k : ℝ} (hd : 0 ≤ δ)
    (close : ∀ i ∈ s, (∑ j ∈ s with near i j, P.real (V i ∩ V j)) ≤ C * P.real (V i))
    (far : ∀ i ∈ s, ∀ j ∈ s, ¬near i j →
      P.real (V i ∩ V j) ≤ (1+δ) * P.real (V i) * P.real (V j))
    (hc : 0 ≤ C) (hk : 0 < k) (hm : k * exp (t/2) ≤ ∑ i ∈ s, P.real (V i)) :
    P.real {w | fluctuation d A X r a strict w ≤ -t} ≤ C / k * exp (-(t/2)) + δ := by
  refine le_trans ?_ (mesh_left h near hd close far hc hk hm (Subset.refl _))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [finite] with w hw
  intro he
  change a * sInf (times X r strict w) - center d A r ≤ -t at he
  have E : w ∈ passage X r strict ((center d A r - t) / a) := by
    rw [passage_iff hw,le_div_iff₀ ha]
    linarith
  have B : (center d A r - t) / a < (center d A r - t/2) / a :=
    div_lt_div_of_pos_right (by linarith) ha
  rw [funext vac]
  exact covered_upper X _ r strict s z (E _ B).1

end Tail
end KiwiLean.S0003
