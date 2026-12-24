import KiwiLean.S0047.BalancedArmSeed_0000
import KiwiLean.S0047.BalancedArmSeed_0010
import KiwiLean.S0047.BalancedArmSeed_0011
import KiwiLean.S0047.BalancedArmSeed_0110
import KiwiLean.S0047.BalancedArmSeed_0111
import KiwiLean.S0047.BalancedArmSeed_1000
import KiwiLean.S0047.BalancedArmSeed_1001
import KiwiLean.S0047.BalancedArmSeed_1100
import KiwiLean.S0047.BalancedArmSeed_1101
import KiwiLean.S0047.BalancedArmSeed_2000
import KiwiLean.S0047.BalancedArmSeed_0200
import KiwiLean.S0047.BalancedArmSeed_0020
import KiwiLean.S0047.BalancedArmSeed_0002
import KiwiLean.S0047.BalancedArmGeometry

/-! Direct small certificates assembled without recomputing any character sum. -/
namespace KiwiLean.S0047.Shape.ArmPacket
open OAI.Saxl
noncomputable section

def shortCheck (a b c d:ℕ) : Bool := BalancedTiny.check a b c d

private def tinyChoices : List (ℕ × ℕ × ℕ × ℕ) := [(0,0,0,0), (0,0,1,0), (0,0,1,1), (0,1,1,0), (0,1,1,1), (1,0,0,0), (1,0,0,1), (1,1,0,0), (1,1,0,1)]

private theorem tiny_choices (a b c d:Fin 2) (h:size a b c d%2=1 ∨ size a b c d=0) :
    (a.val,b.val,c.val,d.val) ∈ tinyChoices := by
  revert a b c d
  decide +kernel

private theorem tiny_fold (P:ℕ→ℕ→ℕ→ℕ→Prop) (h0000:P 0 0 0 0) (h0010:P 0 0 1 0) (h0011:P 0 0 1 1) (h0110:P 0 1 1 0) (h0111:P 0 1 1 1) (h1000:P 1 0 0 0) (h1001:P 1 0 0 1) (h1100:P 1 1 0 0) (h1101:P 1 1 0 1)
    (a b c d:Fin 2) (h:size a b c d%2=1 ∨ size a b c d=0) : P a b c d := by
  have canon (q:ℕ×ℕ×ℕ×ℕ) (g:q∈tinyChoices) : P q.1 q.2.1 q.2.2.1 q.2.2.2:=by
    simp only [tinyChoices,List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0000
    · exact h0010
    · exact h0011
    · exact h0110
    · exact h0111
    · exact h1000
    · exact h1001
    · exact h1100
    · exact h1101
  exact canon _ (tiny_choices a b c d h)

attribute [local irreducible] BalancedTiny.check in
theorem tiny_masks (a b c d:Fin 2) (h:size a b c d%2=1 ∨ size a b c d=0) :
    shortCheck a b c d=true :=
  tiny_fold (fun i j k l=>BalancedTiny.check i j k l=true) BalancedTiny.v0000 BalancedTiny.v0010 BalancedTiny.v0011 BalancedTiny.v0110 BalancedTiny.v0111 BalancedTiny.v1000 BalancedTiny.v1001 BalancedTiny.v1100 BalancedTiny.v1101 a b c d h

theorem small_pair_one : shortCheck 2 0 0 0=true := BalancedTiny.v2000
theorem small_pair_two : shortCheck 0 2 0 0=true := BalancedTiny.v0200
theorem small_pair_three : shortCheck 0 0 2 0=true := BalancedTiny.v0020
theorem small_pair_four : shortCheck 0 0 0 2=true := BalancedTiny.v0002

#print axioms tiny_masks
end
end KiwiLean.S0047.Shape.ArmPacket
