import KiwiLean.R411.ScoreData17
import KiwiLean.R411.ScoreData40
import KiwiLean.R411.ScoreData55
import KiwiLean.R411.ScoreData67
import KiwiLean.R411.ScoreData77
import KiwiLean.R411.ScoreData85
import KiwiLean.R411.ScoreData93
import Mathlib.Tactic.IntervalCases

/-! # Admissible functions attaining the tabulated derivative bounds -/
namespace KiwiLean.R411.HighTable
set_option autoImplicit false

set_option maxHeartbeats 1000000 in
theorem completed {n : ℕ} (hn : 17 ≤ n) (hu : n < 100) : Done n := by
  interval_cases n
  · exact done17
  · exact done18
  · exact done19
  · exact done20
  · exact done21
  · exact done22
  · exact done23
  · exact done24
  · exact done25
  · exact done26
  · exact done27
  · exact done28
  · exact done29
  · exact done30
  · exact done31
  · exact done32
  · exact done33
  · exact done34
  · exact done35
  · exact done36
  · exact done37
  · exact done38
  · exact done39
  · exact done40
  · exact done41
  · exact done42
  · exact done43
  · exact done44
  · exact done45
  · exact done46
  · exact done47
  · exact done48
  · exact done49
  · exact done50
  · exact done51
  · exact done52
  · exact done53
  · exact done54
  · exact done55
  · exact done56
  · exact done57
  · exact done58
  · exact done59
  · exact done60
  · exact done61
  · exact done62
  · exact done63
  · exact done64
  · exact done65
  · exact done66
  · exact done67
  · exact done68
  · exact done69
  · exact done70
  · exact done71
  · exact done72
  · exact done73
  · exact done74
  · exact done75
  · exact done76
  · exact done77
  · exact done78
  · exact done79
  · exact done80
  · exact done81
  · exact done82
  · exact done83
  · exact done84
  · exact done85
  · exact done86
  · exact done87
  · exact done88
  · exact done89
  · exact done90
  · exact done91
  · exact done92
  · exact done93
  · exact done94
  · exact done95
  · exact done96
  · exact done97
  · exact done98
  · exact done99

theorem witness {n k : ℕ} (hn : 17 ≤ n) (hu : n < 100) (hk : 1 ≤ k) (hr : k+4 ≤ n) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ (score n k:ℝ)/10^9 * Spline.D n k ≤ |iteratedDeriv k f 0| :=
  completed hn hu k hk hr

#print axioms witness
end KiwiLean.R411.HighTable
