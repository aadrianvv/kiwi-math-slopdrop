import KiwiLean.R411.IntervalData17
import KiwiLean.R411.IntervalData36
import KiwiLean.R411.IntervalData47
import KiwiLean.R411.IntervalData56
import KiwiLean.R411.IntervalData64
import KiwiLean.R411.IntervalData71
import KiwiLean.R411.IntervalData77
import KiwiLean.R411.IntervalData82
import KiwiLean.R411.IntervalData87
import KiwiLean.R411.IntervalData92
import KiwiLean.R411.IntervalData96
import Mathlib.Tactic.IntervalCases

/-! # Verification of the stationary windows in intermediate orders -/
namespace KiwiLean.R411.HighTable

set_option maxHeartbeats 1000000 in
theorem verified {n : ℕ} (hn : 17 ≤ n) (hu : n < 100) : Verified n := by
  interval_cases n
  · exact order17
  · exact order18
  · exact order19
  · exact order20
  · exact order21
  · exact order22
  · exact order23
  · exact order24
  · exact order25
  · exact order26
  · exact order27
  · exact order28
  · exact order29
  · exact order30
  · exact order31
  · exact order32
  · exact order33
  · exact order34
  · exact order35
  · exact order36
  · exact order37
  · exact order38
  · exact order39
  · exact order40
  · exact order41
  · exact order42
  · exact order43
  · exact order44
  · exact order45
  · exact order46
  · exact order47
  · exact order48
  · exact order49
  · exact order50
  · exact order51
  · exact order52
  · exact order53
  · exact order54
  · exact order55
  · exact order56
  · exact order57
  · exact order58
  · exact order59
  · exact order60
  · exact order61
  · exact order62
  · exact order63
  · exact order64
  · exact order65
  · exact order66
  · exact order67
  · exact order68
  · exact order69
  · exact order70
  · exact order71
  · exact order72
  · exact order73
  · exact order74
  · exact order75
  · exact order76
  · exact order77
  · exact order78
  · exact order79
  · exact order80
  · exact order81
  · exact order82
  · exact order83
  · exact order84
  · exact order85
  · exact order86
  · exact order87
  · exact order88
  · exact order89
  · exact order90
  · exact order91
  · exact order92
  · exact order93
  · exact order94
  · exact order95
  · exact order96
  · exact order97
  · exact order98
  · exact order99

#print axioms verified
end KiwiLean.R411.HighTable
