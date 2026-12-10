module

public import KiwiLean.Wave39_8

/-! Moment identities for the threshold groups in the 70-vertex profile. -/

@[expose] public section
namespace KiwiLean.Wave39_8

open Finset

/-- Sum of degree deficits below the cutoff. -/
def lowDeficit (d : Profile) (a : ℕ) : ℕ := ∑ v ∈ low d a, (a - d v)

/-- Second moment of the same deficits. -/
def lowDeficitSquare (d : Profile) (a : ℕ) : ℕ := ∑ v ∈ low d a, (a - d v) ^ 2

/-- Number of odd degrees in the upper threshold group, viewed as an integer. -/
def highOdd (d : Profile) (j : ℕ) : ℤ := ∑ v ∈ high d j, parity (d v)

/-- Number of odd degrees in the lower threshold group, viewed as an integer. -/
def lowOdd (d : Profile) (a : ℕ) : ℤ := ∑ v ∈ low d a, parity (d v)

theorem low_high_partition (d : Profile) (a : ℕ) :
    Disjoint (low d a) (high d (a+1)) ∧ low d a ∪ high d (a+1) = univ := by
  constructor
  · refine Finset.disjoint_left.mpr fun v hv hu => ?_
    have hl : d v ≤ a := (mem_filter.mp hv).2
    have hh : a+1 ≤ d v := (mem_filter.mp hu).2
    omega
  · ext v
    simp only [low, high, mem_union, mem_filter, mem_univ, true_and, iff_true]
    omega

theorem low_degreeTotal_cast (d : Profile) (a : ℕ) :
    (degreeTotal d (low d a) : ℤ) = (a : ℤ) * ((low d a).card : ℤ) - (lowDeficit d a : ℤ) := by
  have hterm (v) (hv : v ∈ low d a) : ((a - d v : ℕ) : ℤ) = (a : ℤ) - (d v : ℤ) :=
    Nat.cast_sub (mem_filter.mp hv).2
  unfold degreeTotal lowDeficit
  push_cast
  rw [Finset.sum_congr rfl hterm, sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul]
  ring

theorem high_card_cast (d : Profile) (a : ℕ) :
    ((high d (a+1)).card : ℤ) = 70 - ((low d a).card : ℤ) := by
  obtain ⟨hd, hu⟩ := low_high_partition d a
  have hc := Finset.card_union_of_disjoint hd
  rw [hu, card_univ, Fintype.card_fin] at hc
  omega

theorem high_degreeTotal_cast {d : Profile} (h : Survives d) (a : ℕ) :
    (degreeTotal d (high d (a+1)) : ℤ) =
      604 - (a : ℤ) * ((low d a).card : ℤ) + (lowDeficit d a : ℤ) := by
  obtain ⟨hd, hu⟩ := low_high_partition d a
  have hsum : degreeTotal d (low d a) + degreeTotal d (high d (a+1)) = 604 := by
    unfold degreeTotal
    rw [← sum_union hd, hu]
    exact h.sum
  have hcast : (degreeTotal d (low d a) : ℤ) + (degreeTotal d (high d (a+1)) : ℤ) = 604 := by
    exact_mod_cast hsum
  rw [low_degreeTotal_cast] at hcast
  linarith only [hcast]

/-- The low-group contribution to the cut demand in terms of its first two deficit moments. -/
theorem slack_eq_moments (d : Profile) (a : ℕ) :
    (∑ v, (d v : ℤ) * max ((a : ℤ) - d v) 0) =
      (a : ℤ) * (lowDeficit d a : ℤ) - (lowDeficitSquare d a : ℤ) := by
  have hf : (∑ v, (d v : ℤ) * max ((a : ℤ) - d v) 0) =
      ∑ v ∈ low d a, (d v : ℤ) * ((a : ℤ) - d v) := by
    unfold low
    rw [sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : d v ≤ a
    · rw [ite_eq_left h, max_eq_left (by omega)]
    · rw [ite_eq_right h, max_eq_right (by omega), mul_zero]
  rw [hf]
  unfold lowDeficit lowDeficitSquare
  push_cast
  rw [Finset.mul_sum, ← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Nat.cast_sub (mem_filter.mp hv).2]
  ring

/-- Complementary-cut demand in terms of the lower group's second deficit moment. -/
theorem cutDemand_moments {d : Profile} (h : Survives d) (a : ℕ) :
    cutDemand d a (high d (a+1)) =
      604 * (a : ℤ) - 4830 + (69 - (a : ℤ)^2) * ((low d a).card : ℤ) +
        (lowDeficitSquare d a : ℤ) + highOdd d (a+1) := by
  have ht :
      (∑ v ∈ high d (a+1), (d v : ℤ)) = (degreeTotal d (high d (a+1)) : ℤ) := by
    simp only [degreeTotal, Nat.cast_sum]
  rw [cutDemand, ht, high_degreeTotal_cast h, high_card_cast, slack_eq_moments, highOdd]
  ring

/-- Specialized demand for the cut used by the low-moment obstruction. -/
theorem cutDemand_eight {d : Profile} (h : Survives d) :
    cutDemand d 8 (high d 9) =
      2 + 5 * ((low d 8).card : ℤ) + (lowDeficitSquare d 8 : ℤ) + highOdd d 9 := by
  rw [cutDemand_moments h 8]
  ring

theorem lowDeficit_le_square (d : Profile) (a : ℕ) :
    lowDeficit d a ≤ lowDeficitSquare d a := by
  unfold lowDeficit lowDeficitSquare
  exact Finset.sum_le_sum (fun _ _ => Nat.le_self_pow (by decide) _)

#print axioms low_degreeTotal_cast
#print axioms high_degreeTotal_cast
#print axioms high_card_cast
#print axioms cutDemand_eight

end KiwiLean.Wave39_8
