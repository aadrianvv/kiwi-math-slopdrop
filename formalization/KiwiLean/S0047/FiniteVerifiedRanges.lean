import KiwiLean.S0047.FiniteBottom
import KiwiLean.S0047.FiniteRadiusResidual
import KiwiLean.S0047.FiniteTwentyEight
import KiwiLean.S0047.FiniteTwentyNine
import KiwiLean.S0047.FiniteThirty
import KiwiLean.S0047.FiniteThirtyOne
import KiwiLean.S0047.FiniteThirtyTwo
import KiwiLean.S0047.FiniteThirtyThree
import KiwiLean.S0047.FiniteThirtyFour
import KiwiLean.S0047.FiniteThirtyFive
import KiwiLean.S0047.FiniteThirtySeven
import KiwiLean.S0047.FiniteThirtyEight
import KiwiLean.S0047.FiniteThirtyNine
import KiwiLean.S0047.FiniteForty
import KiwiLean.S0047.FiniteFortyOne
import KiwiLean.S0047.FiniteFortyTwo
import KiwiLean.S0047.FiniteFortyThree
import KiwiLean.S0047.FiniteFortyFour
import KiwiLean.S0047.FiniteFortySeven
import KiwiLean.S0047.FiniteFortyNine
import KiwiLean.S0047.FiniteFiftyOne
import KiwiLean.S0047.FiniteFiftyThree
import KiwiLean.S0047.FiniteSixtyOne

/-! Assemble the low, middle, odd and large ranges with a single
existential conclusion. This exposes the exact remaining degrees. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape
set_option maxHeartbeats 1500000

theorem initial_through_25 (n : ℕ) (lo : 10 ≤ n) (hi : n ≤ 25) : Goal n := by
  by_cases early : n ≤ 24
  · exact initial_interval n lo early
  have E : n = 25 := by omega
  subst n
  exact ⟨_,_,base25 15 (by decide) (by decide) (canonicalTableau _ (finiteSource_card 15))⟩

theorem verified_ranges (n : ℕ) (lo : 10 ≤ n)
    (range : n ≤ 25 ∨ 28 ≤ n ∧ n ≤ 44 ∨ 45 ≤ n ∧ n % 2 = 1 ∨ 65 ≤ n) :
    Goal n := by
  by_cases early : n ≤ 25
  · exact initial_through_25 n lo early
  by_cases late : 65 ≤ n
  · exact split_square_from_sixty_five n late
  by_cases stair : n = 36 ∨ n = 45 ∨ n = 55
  · exact outside_active stair
  have E : n = 28 ∨
      n = 29 ∨
      n = 30 ∨
      n = 31 ∨
      n = 32 ∨
      n = 33 ∨
      n = 34 ∨
      n = 35 ∨
      n = 37 ∨
      n = 38 ∨
      n = 39 ∨
      n = 40 ∨
      n = 41 ∨
      n = 42 ∨
      n = 43 ∨
      n = 44 ∨
      n = 47 ∨
      n = 49 ∨
      n = 51 ∨
      n = 53 ∨
      n = 57 ∨
      n = 59 ∨
      n = 61 ∨
      n = 63 := by omega
  rcases E with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,degree_28_optimal (canonicalTableau _ (finiteSource_card 18))⟩
  · exact ⟨_,_,TwentyNine.degree_29_optimal (canonicalTableau _ (finiteSource_card 19))⟩
  · exact ⟨_,_,Seven.degree_30_optimal (canonicalTableau _ (finiteSource_card 20))⟩
  · exact ⟨_,_,ThirtyOne.degree_31_optimal (canonicalTableau _ (finiteSource_card 21))⟩
  · exact ⟨_,_,ThirtyTwo.degree_32_optimal (canonicalTableau _ (finiteSource_card 22))⟩
  · exact ⟨_,_,ThirtyThree.degree_33_optimal (canonicalTableau _ (finiteSource_card 23))⟩
  · exact ⟨_,_,Seven.degree_34_optimal (canonicalTableau _ (finiteSource_card 24))⟩
  · exact ⟨_,_,ThirtyFive.degree_35_optimal (canonicalTableau _ (finiteSource_card 25))⟩
  · exact ⟨_,_,ThirtySeven.degree_37_optimal (canonicalTableau _ (finiteSource_card 27))⟩
  · exact ⟨_,_,Eight.degree_38_optimal (canonicalTableau _ (finiteSource_card 28))⟩
  · exact ⟨_,_,ThirtyNine.degree_39_optimal (canonicalTableau _ (finiteSource_card 29))⟩
  · exact ⟨_,_,Eight.Two.degree_40_optimal (canonicalTableau _ (finiteSource_card 30))⟩
  · exact ⟨_,_,FortyOne.degree_41_optimal (canonicalTableau _ (finiteSource_card 31))⟩
  · exact ⟨_,_,Eight.degree_42_optimal (canonicalTableau _ (finiteSource_card 32))⟩
  · exact ⟨_,_,FortyThree.degree_43_optimal (canonicalTableau _ (finiteSource_card 33))⟩
  · exact ⟨_,_,Eight.Four.degree_44_optimal (canonicalTableau _ (finiteSource_card 34))⟩
  · exact ⟨_,_,Nine.degree_47_optimal (canonicalTableau _ (finiteSource_card 37))⟩
  · exact ⟨_,_,Nine.Two.degree_49_optimal (canonicalTableau _ (finiteSource_card 39))⟩
  · exact ⟨_,_,Nine.degree_51_optimal (canonicalTableau _ (finiteSource_card 41))⟩
  · exact ⟨_,_,Nine.Four.degree_53_optimal (canonicalTableau _ (finiteSource_card 43))⟩
  · exact Radius.degree57
  · exact Radius.degree59
  · exact ⟨_,_,SixtyOne.degree_61_optimal (canonicalTableau _ (finiteSource_card 51))⟩
  · exact Radius.degree63

theorem split_square_from_remaining
    (remaining : ∀ n : ℕ, n = 26 ∨ n = 27 ∨ (46 ≤ n ∧ n ≤ 64 ∧ n % 2 = 0) →
      Goal n) (n : ℕ) (lo : 10 ≤ n) : Goal n := by
  by_cases h : n = 26 ∨ n = 27 ∨ (46 ≤ n ∧ n ≤ 64 ∧ n % 2 = 0)
  · exact remaining n h
  exact verified_ranges n lo (by omega)

#print axioms verified_ranges
#print axioms split_square_from_remaining
end
end KiwiLean.S0047.FiniteCore
