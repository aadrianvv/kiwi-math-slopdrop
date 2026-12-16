import KiwiLean.R412.RationalRanges
import KiwiLean.R412.ClockWeights
import KiwiLean.R412.BucketUnion

/-!
# R412: arithmetic for the actual observed bands and weighted buckets

Assignments which tie are not discarded. Every label, including each
repetition, contributes its own mass at its designated vertex in the
appropriate half-open band of its observed terminal diameter.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Perturbation.Exact
open Threshold Bump Bump.Exact Shifts.Exact Tuples

variable {X I Ω A : Type*}

def diameter (d : X → X → ℚ) (U : Finset X) : ℚ :=
  max 1 (if h : (U ×ˢ U).Nonempty then (U ×ˢ U).sup' h (fun p => d p.1 p.2) else 0)

def weight [DecidableEq X] (B : Weights I X) (z : I → X) (d : X → X → ℚ) (r : ℚ)
    (x : X) :=
  ∑ i ∈ B.labels.filter (fun i => diameter d (B.points i) ∈ Set.Ico r (2*r))
      with z i = x, B.mass i

theorem diameter_eq {d : X → X → ℚ} {D : PseudoMetricSpace X} (hd : Scores d D) (U : Finset X) :
    (diameter d U:ℝ) = size D U := by
  rw [diameter,size,Bump.peak,Rat.cast_max,Rat.cast_one]
  split
  · next h => rw [sup_cast h (fun p => hd p.1 p.2)]
  rw [Rat.cast_zero]

theorem weight_eq [DecidableEq X] {d : X → X → ℚ} {D : PseudoMetricSpace X}
    {B : Weights I X} {W : Family I X} (hb : B.Models W) (hd : Scores d D)
    (z : I → X) (r : ℚ) (x : X) : (weight B z d r x:ℝ) = observed W z D r x := by
  classical
  have he (i : I) : diameter d (B.points i) ∈ Set.Ico r (2*r) ↔
      size D (W.points i) ∈ Set.Ico (r:ℝ) (2*r) := by
    rw [hb.points,← diameter_eq hd,Set.mem_Ico,Set.mem_Ico]
    exact_mod_cast Iff.rfl
  rw [weight,Rat.cast_sum,observed,band]
  refine sum_congr ?_ (fun _ _ => hb.mass _)
  ext i
  simp only [mem_filter,hb.labels,he]

variable [Fintype X] [Fintype A]

def bill (w : X → ℚ) (R : Ω → X → X → Bool) (σ : Ω) (x : X) :=
  ∑ z, if R σ x z then w z else 0

def over (w : A → X → ℚ) (R : A → Ω → X → X → Bool) (B : ℚ) (σ : Ω) :=
  decide (∃ i x, B ≤ bill (w i) (R i) σ x)

variable {w : A → X → ℚ} {W : A → X → ℝ} {R : A → Ω → X → X → Bool}
    {S : A → Ω → X → X → Prop}

theorem over_iff (hw : ∀ i x, (w i x:ℝ) = W i x)
    (hr : ∀ i σ x z, R i σ x z = true ↔ S i σ x z) (B : ℚ) (σ : Ω) :
    over w R B σ = true ↔ overload W S B σ := by
  classical
  have he (i : A) (x : X) : (bill (w i) (R i) σ x:ℝ) = bucket (W i) (S i) σ x := by
    rw [bill,Rat.cast_sum,bucket]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : R i σ x z = true
    · rw [ite_eq_left hz,ite_eq_left ((hr i σ x z).mp hz),hw]
    rw [ite_eq_right hz,ite_eq_right (mt (hr i σ x z).mpr hz),Rat.cast_zero]
  rw [over,decide_eq_true_iff,overload]
  exact exists_congr fun i => exists_congr fun x => by
    rw [← he]
    exact_mod_cast Iff.rfl

#print axioms weight_eq
#print axioms over_iff
end KiwiLean.R412.Perturbation.Exact
