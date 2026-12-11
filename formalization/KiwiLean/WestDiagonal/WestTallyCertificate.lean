import KiwiLean.WestDiagonal.WestTallyBlock12
import KiwiLean.WestDiagonal.WestTallyBlock13
import KiwiLean.WestDiagonal.WestTallyBlock14
import KiwiLean.WestDiagonal.WestTallyBlock15
import KiwiLean.WestDiagonal.WestTallyBlock16
import KiwiLean.WestDiagonal.WestTallyBlock17
import KiwiLean.WestDiagonal.WestTallyBlock18
import KiwiLean.WestDiagonal.WestTallyBlock21
import KiwiLean.WestDiagonal.WestTallyBlock23
import KiwiLean.WestDiagonal.WestTallyBlock24
import KiwiLean.WestDiagonal.WestTallyBlock25
import KiwiLean.WestDiagonal.WestTallyBlock26
import KiwiLean.WestDiagonal.WestTallyBlock27
import KiwiLean.WestDiagonal.WestTallyBlock28
import KiwiLean.WestDiagonal.WestTallyBlock31
import KiwiLean.WestDiagonal.WestTallyBlock32
import KiwiLean.WestDiagonal.WestTallyBlock34
import KiwiLean.WestDiagonal.WestTallyBlock35
import KiwiLean.WestDiagonal.WestTallyBlock36
import KiwiLean.WestDiagonal.WestTallyBlock37
import KiwiLean.WestDiagonal.WestTallyBlock38
import KiwiLean.WestDiagonal.WestTallyBlock41
import KiwiLean.WestDiagonal.WestTallyBlock42
import KiwiLean.WestDiagonal.WestTallyBlock43
import KiwiLean.WestDiagonal.WestTallyBlock45
import KiwiLean.WestDiagonal.WestTallyBlock46
import KiwiLean.WestDiagonal.WestTallyBlock47
import KiwiLean.WestDiagonal.WestTallyBlock48
import KiwiLean.WestDiagonal.WestTallyBlock51
import KiwiLean.WestDiagonal.WestTallyBlock52
import KiwiLean.WestDiagonal.WestTallyBlock53
import KiwiLean.WestDiagonal.WestTallyBlock54
import KiwiLean.WestDiagonal.WestTallyBlock56
import KiwiLean.WestDiagonal.WestTallyBlock57
import KiwiLean.WestDiagonal.WestTallyBlock58
import KiwiLean.WestDiagonal.WestTallyBlock61
import KiwiLean.WestDiagonal.WestTallyBlock62
import KiwiLean.WestDiagonal.WestTallyBlock63
import KiwiLean.WestDiagonal.WestTallyBlock64
import KiwiLean.WestDiagonal.WestTallyBlock65
import KiwiLean.WestDiagonal.WestTallyBlock67
import KiwiLean.WestDiagonal.WestTallyBlock68
import KiwiLean.WestDiagonal.WestTallyBlock71
import KiwiLean.WestDiagonal.WestTallyBlock72
import KiwiLean.WestDiagonal.WestTallyBlock73
import KiwiLean.WestDiagonal.WestTallyBlock74
import KiwiLean.WestDiagonal.WestTallyBlock75
import KiwiLean.WestDiagonal.WestTallyBlock76
import KiwiLean.WestDiagonal.WestTallyBlock78
import KiwiLean.WestDiagonal.WestTallyBlock81
import KiwiLean.WestDiagonal.WestTallyBlock82
import KiwiLean.WestDiagonal.WestTallyBlock83
import KiwiLean.WestDiagonal.WestTallyBlock84
import KiwiLean.WestDiagonal.WestTallyBlock85
import KiwiLean.WestDiagonal.WestTallyBlock86
import KiwiLean.WestDiagonal.WestTallyBlock87
namespace KiwiLean.Wave56_7
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem tallyPrefixSum_certificate :
    (tallyPrefixes.map fastTallyPrefix).sum = Nat.ofDigits tallyRadix tallyFrequencies := by
  rw [tallyPrefixSum_blocks,show tallyAlphabet.product tallyAlphabet = [(1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (3,1), (3,2), (3,3), (3,4), (3,5), (3,6), (3,7), (3,8), (4,1), (4,2), (4,3), (4,4), (4,5), (4,6), (4,7), (4,8), (5,1), (5,2), (5,3), (5,4), (5,5), (5,6), (5,7), (5,8), (6,1), (6,2), (6,3), (6,4), (6,5), (6,6), (6,7), (6,8), (7,1), (7,2), (7,3), (7,4), (7,5), (7,6), (7,7), (7,8), (8,1), (8,2), (8,3), (8,4), (8,5), (8,6), (8,7), (8,8)] by decide +kernel]
  simp only [List.map_cons,List.map_nil,tallyBlockSum_self,
    tallyBlock12,tallyBlock13,tallyBlock14,tallyBlock15,tallyBlock16,tallyBlock17,tallyBlock18,tallyBlock21,tallyBlock23,tallyBlock24,tallyBlock25,tallyBlock26,tallyBlock27,tallyBlock28,tallyBlock31,tallyBlock32,tallyBlock34,tallyBlock35,tallyBlock36,tallyBlock37,tallyBlock38,tallyBlock41,tallyBlock42,tallyBlock43,tallyBlock45,tallyBlock46,tallyBlock47,tallyBlock48,tallyBlock51,tallyBlock52,tallyBlock53,tallyBlock54,tallyBlock56,tallyBlock57,tallyBlock58,tallyBlock61,tallyBlock62,tallyBlock63,tallyBlock64,tallyBlock65,tallyBlock67,tallyBlock68,tallyBlock71,tallyBlock72,tallyBlock73,tallyBlock74,tallyBlock75,tallyBlock76,tallyBlock78,tallyBlock81,tallyBlock82,tallyBlock83,tallyBlock84,tallyBlock85,tallyBlock86,tallyBlock87]
  decide +kernel
#print axioms tallyPrefixSum_certificate
end KiwiLean.Wave56_7
