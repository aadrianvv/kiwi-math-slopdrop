import KiwiLean.R007.ArrayHarris
import KiwiLean.R007.FixedSizeArrays

/-! # Increasing events for the ordered pair of wings -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal NNReal Classical Topology

theorem PositivePair.event {α : Type} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {P : Measure α} [IsProbabilityMeasure P]
    {R : α → α → Prop} (hp : PositivePair P R) {A B : Set α}
    (hA : ∀ x y, R x y → x ∈ A → y ∈ A) (hB : ∀ x y, R x y → x ∈ B → y ∈ B) :
    P.real A * P.real B ≤ P.real (A ∩ B) := by
  let I (S : Set α) := S.indicator (fun _ => (1:ℝ≥0∞))
  have hi {S : Set α} (hs : ∀ x y, R x y → x ∈ S → y ∈ S) (x y : α) (h : R x y) :
      I S x ≤ I S y := by
    by_cases hx : x ∈ S
    · simp [I,hx,hs _ _ h hx]
    simp [I,hx]
  have h := hp (I A) (I B) (hi hA) (hi hB)
  have he (S : Set α) : (∫⁻ x, I S x ∂P) = P S := by
    simp [I,lintegral_indicator (Set.to_countable S).measurableSet]
  have he' : (fun x => I A x * I B x) = I (A ∩ B) := by
    funext x
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [I,ha,hb]
  rw [he,he,he',he] at h
  simpa only [measureReal_def,ENNReal.toReal_mul] using
    ENNReal.toReal_mono (measure_ne_top P _) h

variable {d : ℕ} {A B : Set (ArrayPair d)}
def Increasing (A : Set (ArrayPair d)) :=
  ∀ x y : ArrayPair d, y.1 ≤ x.1 → x.2 ≤ y.2 → x ∈ A → y ∈ A

theorem Increasing.inter (hA : Increasing A) (hB : Increasing B) : Increasing (A ∩ B) :=
  fun x y h k p => ⟨hA x y h k p.1,hB x y h k p.2⟩

theorem Increasing.harris (hA : Increasing A) (hB : Increasing B) (q : Tilt) :
    (pairLaw q d).real A * (pairLaw q d).real B ≤ (pairLaw q d).real (A ∩ B) := by
  let μ (i : Fin d) := geometricMeasure (geomSuccess q i.val)
  have hp := PositivePair.pi μ (R:=fun x y => y ≤ x) (fun x y => le_total y x)
  have hq := PositivePair.pi μ (R:=fun x y => x ≤ y) le_total
  exact (hp.prod hq (fun _ _ => le_rfl) (fun _ _ => le_rfl)).event
    (fun x y h => hA x y h.1 h.2) (fun x y h => hB x y h.1 h.2)

#print axioms Increasing.harris
end KiwiLean.R007.Switch.Low
