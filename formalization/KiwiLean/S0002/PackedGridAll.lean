import KiwiLean.S0002.PackedGrid00
import KiwiLean.S0002.PackedGrid01
import KiwiLean.S0002.PackedGrid02
import KiwiLean.S0002.PackedGrid03
import KiwiLean.S0002.PackedGrid04
import KiwiLean.S0002.PackedGrid05
import KiwiLean.S0002.PackedGrid06
import KiwiLean.S0002.PackedGrid07
import KiwiLean.S0002.PackedGrid08
import KiwiLean.S0002.PackedGrid09
import KiwiLean.S0002.PackedGrid10
import KiwiLean.S0002.PackedGrid11
import KiwiLean.S0002.PackedGrid12
import KiwiLean.S0002.PackedGrid13
import KiwiLean.S0002.PackedGrid14
import KiwiLean.S0002.PackedGrid15
import KiwiLean.S0002.PackedGrid16
import Mathlib.Tactic.IntervalCases

namespace KiwiLean.S0002.PackedQPolynomial
theorem packed_grid_nonnegative (n : ℕ) (hn : n≤48) : Numerical.differenceN (n:ℤ) ((2:ℤ)^365)=0 := by
  interval_cases n
  · exact packed_grid_0
  · exact packed_grid_1
  · exact packed_grid_2
  · exact packed_grid_3
  · exact packed_grid_4
  · exact packed_grid_5
  · exact packed_grid_6
  · exact packed_grid_7
  · exact packed_grid_8
  · exact packed_grid_9
  · exact packed_grid_10
  · exact packed_grid_11
  · exact packed_grid_12
  · exact packed_grid_13
  · exact packed_grid_14
  · exact packed_grid_15
  · exact packed_grid_16
  · exact packed_grid_17
  · exact packed_grid_18
  · exact packed_grid_19
  · exact packed_grid_20
  · exact packed_grid_21
  · exact packed_grid_22
  · exact packed_grid_23
  · exact packed_grid_24
  · exact packed_grid_25
  · exact packed_grid_26
  · exact packed_grid_27
  · exact packed_grid_28
  · exact packed_grid_29
  · exact packed_grid_30
  · exact packed_grid_31
  · exact packed_grid_32
  · exact packed_grid_33
  · exact packed_grid_34
  · exact packed_grid_35
  · exact packed_grid_36
  · exact packed_grid_37
  · exact packed_grid_38
  · exact packed_grid_39
  · exact packed_grid_40
  · exact packed_grid_41
  · exact packed_grid_42
  · exact packed_grid_43
  · exact packed_grid_44
  · exact packed_grid_45
  · exact packed_grid_46
  · exact packed_grid_47
  · exact packed_grid_48
end KiwiLean.S0002.PackedQPolynomial
