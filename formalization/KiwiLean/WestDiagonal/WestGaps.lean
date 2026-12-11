import KiwiLean.WestDiagonal.WestEulerianRiccati
import KiwiLean.WestDiagonal.WestEGFAssembly

namespace KiwiLean.Wave56_7

open Polynomial
open scoped BigOperators
local notation "R" => Polynomial ℝ
local notation "P" => PowerSeries R

theorem westSubset_convolution (s : Finset Nat) (f g : Nat → R) :
    (∑ u ∈ s.powerset, f u.card * g ((s \ u).card)) =
      westChooseConv f g s.card := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun u : Finset Nat => u.card)
    (t := Finset.range (s.card+1))
    (fun u hu => Finset.mem_range.mpr (by
      have h := Finset.card_le_card (Finset.mem_powerset.mp hu)
      omega))]
  unfold westChooseConv
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.powersetCard_eq_filter]
  calc
    _ = ∑ _u ∈ s.powersetCard i, f i * g (s.card-i) := by
      apply Finset.sum_congr rfl
      intro u hu
      obtain ⟨hU,hI⟩ := Finset.mem_powersetCard.mp hu
      rw [Finset.card_sdiff_of_subset hU,hI]
    _ = _ := by simp [Finset.card_powersetCard,nsmul_eq_mul,mul_assoc]

/-- A sum over all ways to split a labelled alphabet into ordered gap
alphabets. Each gap weight depends only on the number of labels in it. -/
noncomputable def westLabelledGaps : List (Nat → R) → Finset Nat → R
  | [], s => if s = ∅ then 1 else 0
  | f :: fs, s => ∑ u ∈ s.powerset, f u.card * westLabelledGaps fs (s \ u)

noncomputable def westGapConvolutions : List (Nat → R) → Nat → R
  | [], n => if n = 0 then 1 else 0
  | f :: fs, n => westChooseConv f (westGapConvolutions fs) n

theorem westLabelledGaps_eq (fs : List (Nat → R)) (s : Finset Nat) :
    westLabelledGaps fs s = westGapConvolutions fs s.card := by
  induction fs generalizing s with
  | nil => simp [westLabelledGaps,westGapConvolutions,Finset.card_eq_zero]
  | cons f fs ih =>
    simp only [westLabelledGaps,westGapConvolutions,ih,westSubset_convolution]

theorem westWeightEGF_unit :
    westWeightEGF (fun n => if n = 0 then (1:R) else 0) = 1 := by
  apply PowerSeries.ext
  intro n
  cases n <;> simp [westEGF_coeff,PowerSeries.coeff_one]

theorem westGapConvolutions_EGF (fs : List (Nat → R)) :
    westWeightEGF (westGapConvolutions fs) = (fs.map westWeightEGF).prod := by
  induction fs with
  | nil => simpa [westGapConvolutions] using westWeightEGF_unit
  | cons f fs ih =>
    rw [List.map_cons,List.prod_cons,← ih,westEGF_mul]
    rfl

/-- Exponential formula for weighted splits into any fixed ordered
number of gaps of arbitrary allowed sizes. -/
theorem westLabelledGaps_EGF (fs : List (Nat → R)) :
    westWeightEGF (fun n => westLabelledGaps fs (Finset.range n)) =
      (fs.map westWeightEGF).prod := by
  simp_rw [westLabelledGaps_eq,Finset.card_range]
  exact westGapConvolutions_EGF fs

#print axioms westLabelledGaps_EGF
end KiwiLean.Wave56_7
