import KiwiLean.S0047.FinitePrefix48Check0
import KiwiLean.S0047.FinitePrefix48Check1
import KiwiLean.S0047.FinitePrefix48Check2
import KiwiLean.S0047.FinitePrefix48Check3
import KiwiLean.S0047.FinitePrefix48Check4
import KiwiLean.S0047.FinitePrefix48Check5
import KiwiLean.S0047.FinitePrefix48Check6
import KiwiLean.S0047.FinitePrefix48Check7
import KiwiLean.S0047.FinitePrefix48Check8
import KiwiLean.S0047.FinitePrefix48Check9
import KiwiLean.S0047.FinitePrefix48Check10
import KiwiLean.S0047.FinitePrefix48Check11
import KiwiLean.S0047.FinitePrefix48Check12
import KiwiLean.S0047.FinitePrefix48Check13
import KiwiLean.S0047.FinitePrefix48Check14
import KiwiLean.S0047.FinitePrefix48Check15
import KiwiLean.S0047.FinitePrefix48Check16
import KiwiLean.S0047.FinitePrefix48Check17
import KiwiLean.S0047.FinitePrefix48Check18
import KiwiLean.S0047.FinitePrefix48Check19
import KiwiLean.S0047.FinitePrefix48Check20
import KiwiLean.S0047.FinitePrefix48Check21
import KiwiLean.S0047.FinitePrefix48Check22

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem covered : Covered book 6 := by
  intro x y lo pos le mass gap
  change 4 < x at lo
  change x+y+5 ≤ 48 at mass
  rcases (by omega : x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 ∨ x=19 ∨ x=20 ∨ x=21 ∨ x=22 ∨ x=23 ∨ x=24) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases (by omega : y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5) with rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,pass5x1⟩
    · exact ⟨_,pass5x2⟩
    · exact ⟨_,pass5x3⟩
    · exact ⟨_,pass5x4⟩
    · exact ⟨_,pass5x5⟩
  · rcases (by omega : y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,pass6x1⟩
    · exact ⟨_,pass6x2⟩
    · exact ⟨_,pass6x3⟩
    · exact ⟨_,pass6x4⟩
    · exact ⟨_,pass6x5⟩
    · exact ⟨_,pass6x6⟩
  · rcases (by omega : y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,pass7x1⟩
    · exact ⟨_,pass7x2⟩
    · exact ⟨_,pass7x3⟩
    · exact ⟨_,pass7x4⟩
    · exact ⟨_,pass7x5⟩
    · exact ⟨_,pass7x6⟩
    · exact ⟨_,pass7x7⟩
  · rcases (by omega : y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,pass8x3⟩
    · exact ⟨_,pass8x4⟩
    · exact ⟨_,pass8x5⟩
    · exact ⟨_,pass8x6⟩
    · exact ⟨_,pass8x7⟩
    · exact ⟨_,pass8x8⟩
  · rcases (by omega : y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,pass9x4⟩
    · exact ⟨_,pass9x5⟩
    · exact ⟨_,pass9x6⟩
    · exact ⟨_,pass9x7⟩
    · exact ⟨_,pass9x8⟩
    · exact ⟨_,pass9x9⟩
  · rcases (by omega : y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,pass10x5⟩
    · exact ⟨_,pass10x6⟩
    · exact ⟨_,pass10x7⟩
    · exact ⟨_,pass10x8⟩
    · exact ⟨_,pass10x9⟩
    · exact ⟨_,pass10x10⟩
  · rcases (by omega : y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,pass11x6⟩
    · exact ⟨_,pass11x7⟩
    · exact ⟨_,pass11x8⟩
    · exact ⟨_,pass11x9⟩
    · exact ⟨_,pass11x10⟩
    · exact ⟨_,pass11x11⟩
  · rcases (by omega : y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,pass12x7⟩
    · exact ⟨_,pass12x8⟩
    · exact ⟨_,pass12x9⟩
    · exact ⟨_,pass12x10⟩
    · exact ⟨_,pass12x11⟩
    · exact ⟨_,pass12x12⟩
  · rcases (by omega : y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,pass13x8⟩
    · exact ⟨_,pass13x9⟩
    · exact ⟨_,pass13x10⟩
    · exact ⟨_,pass13x11⟩
    · exact ⟨_,pass13x12⟩
    · exact ⟨_,pass13x13⟩
  · rcases (by omega : y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=14) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,pass14x9⟩
    · exact ⟨_,pass14x10⟩
    · exact ⟨_,pass14x11⟩
    · exact ⟨_,pass14x12⟩
    · exact ⟨_,pass14x13⟩
    · exact ⟨_,pass14x14⟩
  · rcases (by omega : y=10 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=14 ∨ y=15) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,pass15x10⟩
    · exact ⟨_,pass15x11⟩
    · exact ⟨_,pass15x12⟩
    · exact ⟨_,pass15x13⟩
    · exact ⟨_,pass15x14⟩
    · exact ⟨_,pass15x15⟩
  · rcases (by omega : y=11 ∨ y=12 ∨ y=13 ∨ y=14 ∨ y=15 ∨ y=16) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,pass16x11⟩
    · exact ⟨_,pass16x12⟩
    · exact ⟨_,pass16x13⟩
    · exact ⟨_,pass16x14⟩
    · exact ⟨_,pass16x15⟩
    · exact ⟨_,pass16x16⟩
  · rcases (by omega : y=12 ∨ y=13 ∨ y=14 ∨ y=15 ∨ y=16 ∨ y=17) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,pass17x12⟩
    · exact ⟨_,pass17x13⟩
    · exact ⟨_,pass17x14⟩
    · exact ⟨_,pass17x15⟩
    · exact ⟨_,pass17x16⟩
    · exact ⟨_,pass17x17⟩
  · rcases (by omega : y=13 ∨ y=14 ∨ y=15 ∨ y=16 ∨ y=17 ∨ y=18) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,pass18x13⟩
    · exact ⟨_,pass18x14⟩
    · exact ⟨_,pass18x15⟩
    · exact ⟨_,pass18x16⟩
    · exact ⟨_,pass18x17⟩
    · exact ⟨_,pass18x18⟩
  · rcases (by omega : y=14 ∨ y=15 ∨ y=16 ∨ y=17 ∨ y=18 ∨ y=19) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,pass19x14⟩
    · exact ⟨_,pass19x15⟩
    · exact ⟨_,pass19x16⟩
    · exact ⟨_,pass19x17⟩
    · exact ⟨_,pass19x18⟩
    · exact ⟨_,pass19x19⟩
  · rcases (by omega : y=15 ∨ y=16 ∨ y=17 ∨ y=18 ∨ y=19 ∨ y=20) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,pass20x15⟩
    · exact ⟨_,pass20x16⟩
    · exact ⟨_,pass20x17⟩
    · exact ⟨_,pass20x18⟩
    · exact ⟨_,pass20x19⟩
    · exact ⟨_,pass20x20⟩
  · rcases (by omega : y=16 ∨ y=17 ∨ y=18 ∨ y=19 ∨ y=20 ∨ y=21) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,pass21x16⟩
    · exact ⟨_,pass21x17⟩
    · exact ⟨_,pass21x18⟩
    · exact ⟨_,pass21x19⟩
    · exact ⟨_,pass21x20⟩
    · exact ⟨_,pass21x21⟩
  · rcases (by omega : y=17 ∨ y=18 ∨ y=19 ∨ y=20 ∨ y=21) with rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,pass22x17⟩
    · exact ⟨_,pass22x18⟩
    · exact ⟨_,pass22x19⟩
    · exact ⟨_,pass22x20⟩
    · exact ⟨_,pass22x21⟩
  · rcases (by omega : y=18 ∨ y=19 ∨ y=20) with rfl|rfl|rfl
    · exact ⟨_,pass23x18⟩
    · exact ⟨_,pass23x19⟩
    · exact ⟨_,pass23x20⟩
  · rcases (by omega : y=19) with rfl
    · exact ⟨_,pass24x19⟩

#print axioms covered
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
