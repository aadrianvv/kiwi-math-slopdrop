import KiwiLean.S0047.BalancedArmCertifiedSeeds
import KiwiLean.S0047.EnlargedLiteralPackingTarget

/-! A single height-four column is also allowed in an even short arm.
It is the sign constituent of the square of the two-by-two rectangle.
Consequently only counts at heights one, two, three need be even. -/
namespace KiwiLean.S0047.Shape.ArmPacket
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ColumnLR

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem single_four : Good 0 0 0 1 :=
  reflected (by decide) (by decide +kernel)

theorem low_even_good (a b c d : ℕ) (A : a%2=0) (B : b%2=0) (C : c%2=0) :
    Good a b c d := by
  have H := admissible_good_of checkedShortArmSeeds a b c 0 (Or.inr ⟨A,B,C,rfl⟩)
  simpa using join_many (by decide) H single_four d

theorem arm_of_low_even {r : ℕ} (ys : List ℕ) (mass : ys.sum = r)
    (cap : ∀ i ∈ ys, i ≤ 4) (parity : ∀ j, 1 ≤ j → j ≤ 3 → ys.count j%2 = 0) :
    SomeSign (armShape (r/2) (1+r%2)) (tailDiagram ys) := by
  have N : size (ys.count 1) (ys.count 2) (ys.count 3) (ys.count 4) = r := by
    rw [←four_card]
    change (tailDiagram ys).card = _
    rw [←pile_short ys cap,columnShape_card,mass]
  have H := low_even_good _ _ _ (ys.count 4) (parity 1 (by decide) (by decide))
    (parity 2 (by decide) (by decide)) (parity 3 (by decide) (by decide))
  change SomeSign (balance (size _ _ _ _)) (tailDiagram ys) at H
  rw [actual_arm_eq,←N]
  exact H

#print axioms single_four
#print axioms arm_of_low_even
end
end KiwiLean.S0047.Shape.ArmPacket
