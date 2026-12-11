import Mathlib.Tactic.IntervalCases
import KiwiLean.AuditC3FourTerm.Batch000
import KiwiLean.AuditC3FourTerm.Batch001
import KiwiLean.AuditC3FourTerm.Batch002
import KiwiLean.AuditC3FourTerm.Batch003
import KiwiLean.AuditC3FourTerm.Batch004
import KiwiLean.AuditC3FourTerm.Batch005
import KiwiLean.AuditC3FourTerm.Batch006
import KiwiLean.AuditC3FourTerm.Batch007
import KiwiLean.AuditC3FourTerm.Batch008
import KiwiLean.AuditC3FourTerm.Batch009
import KiwiLean.AuditC3FourTerm.Batch010
import KiwiLean.AuditC3FourTerm.Batch011
import KiwiLean.AuditC3FourTerm.Batch012
import KiwiLean.AuditC3FourTerm.Batch013
import KiwiLean.AuditC3FourTerm.Batch014
import KiwiLean.AuditC3FourTerm.Batch015
import KiwiLean.AuditC3FourTerm.Batch016
import KiwiLean.AuditC3FourTerm.Batch017
import KiwiLean.AuditC3FourTerm.Batch018
import KiwiLean.AuditC3FourTerm.Batch019
import KiwiLean.AuditC3FourTerm.Batch020
import KiwiLean.AuditC3FourTerm.Batch021
import KiwiLean.AuditC3FourTerm.Batch022
import KiwiLean.AuditC3FourTerm.Batch023
import KiwiLean.AuditC3FourTerm.Batch024
import KiwiLean.AuditC3FourTerm.Batch025
import KiwiLean.AuditC3FourTerm.Batch026
import KiwiLean.AuditC3FourTerm.Batch027
import KiwiLean.AuditC3FourTerm.Batch028
import KiwiLean.AuditC3FourTerm.Batch029
import KiwiLean.AuditC3FourTerm.Batch030
import KiwiLean.AuditC3FourTerm.Batch031
import KiwiLean.AuditC3FourTerm.Batch032
import KiwiLean.AuditC3FourTerm.Batch033
import KiwiLean.AuditC3FourTerm.Batch034
import KiwiLean.AuditC3FourTerm.Batch035
import KiwiLean.AuditC3FourTerm.Batch036
import KiwiLean.AuditC3FourTerm.Batch037
import KiwiLean.AuditC3FourTerm.Batch038
import KiwiLean.AuditC3FourTerm.Batch039
import KiwiLean.AuditC3FourTerm.Batch040
import KiwiLean.AuditC3FourTerm.Batch041
import KiwiLean.AuditC3FourTerm.Batch042
import KiwiLean.AuditC3FourTerm.Batch043
import KiwiLean.AuditC3FourTerm.Batch044
import KiwiLean.AuditC3FourTerm.Batch045
import KiwiLean.AuditC3FourTerm.Batch046
import KiwiLean.AuditC3FourTerm.Batch047
import KiwiLean.AuditC3FourTerm.Batch048
import KiwiLean.AuditC3FourTerm.Batch049
import KiwiLean.AuditC3FourTerm.Batch050
import KiwiLean.AuditC3FourTerm.Batch051
import KiwiLean.AuditC3FourTerm.Batch052
import KiwiLean.AuditC3FourTerm.Batch053
import KiwiLean.AuditC3FourTerm.Batch054
import KiwiLean.AuditC3FourTerm.Batch055
import KiwiLean.AuditC3FourTerm.Batch056
import KiwiLean.AuditC3FourTerm.Batch057
import KiwiLean.AuditC3FourTerm.Batch058
import KiwiLean.AuditC3FourTerm.Batch059
import KiwiLean.AuditC3FourTerm.Batch060
import KiwiLean.AuditC3FourTerm.Batch061
import KiwiLean.AuditC3FourTerm.Batch062
import KiwiLean.AuditC3FourTerm.Batch063
import KiwiLean.AuditC3FourTerm.Batch064
import KiwiLean.AuditC3FourTerm.Batch065
import KiwiLean.AuditC3FourTerm.Batch066
import KiwiLean.AuditC3FourTerm.Batch067
import KiwiLean.AuditC3FourTerm.Batch068
import KiwiLean.AuditC3FourTerm.Batch069
import KiwiLean.AuditC3FourTerm.Batch070
import KiwiLean.AuditC3FourTerm.Batch071
import KiwiLean.AuditC3FourTerm.Batch072
import KiwiLean.AuditC3FourTerm.Batch073
import KiwiLean.AuditC3FourTerm.Batch074
import KiwiLean.AuditC3FourTerm.Batch075
import KiwiLean.AuditC3FourTerm.Batch076
import KiwiLean.AuditC3FourTerm.Batch077
import KiwiLean.AuditC3FourTerm.Batch078
import KiwiLean.AuditC3FourTerm.Batch079
import KiwiLean.AuditC3FourTerm.Batch080
import KiwiLean.AuditC3FourTerm.Batch081
import KiwiLean.AuditC3FourTerm.Batch082
import KiwiLean.AuditC3FourTerm.Batch083
import KiwiLean.AuditC3FourTerm.Batch084
import KiwiLean.AuditC3FourTerm.Batch085
import KiwiLean.AuditC3FourTerm.Batch086
import KiwiLean.AuditC3FourTerm.Batch087
import KiwiLean.AuditC3FourTerm.Batch088
import KiwiLean.AuditC3FourTerm.Batch089
import KiwiLean.AuditC3FourTerm.Batch090
import KiwiLean.AuditC3FourTerm.Batch091
import KiwiLean.AuditC3FourTerm.Batch092

namespace KiwiLean.AuditC3
set_option maxHeartbeats 0

private theorem degree9 (l : ℕ) (hl : l < 9) :
    ∃ r : List ℕ, r.length = 9-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 9 l r := by
  interval_cases l
  · exact cert_9_0
  · exact cert_9_1
  · exact cert_9_2
  · exact cert_9_3
  · exact cert_9_4
  · exact cert_9_5
  · exact cert_9_6
  · exact cert_9_7
  · exact cert_9_8

private theorem degree10 (l : ℕ) (hl : l < 10) :
    ∃ r : List ℕ, r.length = 10-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 10 l r := by
  interval_cases l
  · exact cert_10_0
  · exact cert_10_1
  · exact cert_10_2
  · exact cert_10_3
  · exact cert_10_4
  · exact cert_10_5
  · exact cert_10_6
  · exact cert_10_7
  · exact cert_10_8
  · exact cert_10_9

private theorem degree11 (l : ℕ) (hl : l < 11) :
    ∃ r : List ℕ, r.length = 11-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 11 l r := by
  interval_cases l
  · exact cert_11_0
  · exact cert_11_1
  · exact cert_11_2
  · exact cert_11_3
  · exact cert_11_4
  · exact cert_11_5
  · exact cert_11_6
  · exact cert_11_7
  · exact cert_11_8
  · exact cert_11_9
  · exact cert_11_10

private theorem degree12 (l : ℕ) (hl : l < 12) :
    ∃ r : List ℕ, r.length = 12-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 12 l r := by
  interval_cases l
  · exact cert_12_0
  · exact cert_12_1
  · exact cert_12_2
  · exact cert_12_3
  · exact cert_12_4
  · exact cert_12_5
  · exact cert_12_6
  · exact cert_12_7
  · exact cert_12_8
  · exact cert_12_9
  · exact cert_12_10
  · exact cert_12_11

private theorem degree13 (l : ℕ) (hl : l < 13) :
    ∃ r : List ℕ, r.length = 13-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 13 l r := by
  interval_cases l
  · exact cert_13_0
  · exact cert_13_1
  · exact cert_13_2
  · exact cert_13_3
  · exact cert_13_4
  · exact cert_13_5
  · exact cert_13_6
  · exact cert_13_7
  · exact cert_13_8
  · exact cert_13_9
  · exact cert_13_10
  · exact cert_13_11
  · exact cert_13_12

private theorem degree14 (l : ℕ) (hl : l < 14) :
    ∃ r : List ℕ, r.length = 14-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 14 l r := by
  interval_cases l
  · exact cert_14_0
  · exact cert_14_1
  · exact cert_14_2
  · exact cert_14_3
  · exact cert_14_4
  · exact cert_14_5
  · exact cert_14_6
  · exact cert_14_7
  · exact cert_14_8
  · exact cert_14_9
  · exact cert_14_10
  · exact cert_14_11
  · exact cert_14_12
  · exact cert_14_13

private theorem degree15 (l : ℕ) (hl : l < 15) :
    ∃ r : List ℕ, r.length = 15-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 15 l r := by
  interval_cases l
  · exact cert_15_0
  · exact cert_15_1
  · exact cert_15_2
  · exact cert_15_3
  · exact cert_15_4
  · exact cert_15_5
  · exact cert_15_6
  · exact cert_15_7
  · exact cert_15_8
  · exact cert_15_9
  · exact cert_15_10
  · exact cert_15_11
  · exact cert_15_12
  · exact cert_15_13
  · exact cert_15_14

private theorem degree16 (l : ℕ) (hl : l < 16) :
    ∃ r : List ℕ, r.length = 16-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 16 l r := by
  interval_cases l
  · exact cert_16_0
  · exact cert_16_1
  · exact cert_16_2
  · exact cert_16_3
  · exact cert_16_4
  · exact cert_16_5
  · exact cert_16_6
  · exact cert_16_7
  · exact cert_16_8
  · exact cert_16_9
  · exact cert_16_10
  · exact cert_16_11
  · exact cert_16_12
  · exact cert_16_13
  · exact cert_16_14
  · exact cert_16_15

private theorem degree17 (l : ℕ) (hl : l < 17) :
    ∃ r : List ℕ, r.length = 17-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 17 l r := by
  interval_cases l
  · exact cert_17_0
  · exact cert_17_1
  · exact cert_17_2
  · exact cert_17_3
  · exact cert_17_4
  · exact cert_17_5
  · exact cert_17_6
  · exact cert_17_7
  · exact cert_17_8
  · exact cert_17_9
  · exact cert_17_10
  · exact cert_17_11
  · exact cert_17_12
  · exact cert_17_13
  · exact cert_17_14
  · exact cert_17_15
  · exact cert_17_16

private theorem degree18 (l : ℕ) (hl : l < 18) :
    ∃ r : List ℕ, r.length = 18-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 18 l r := by
  interval_cases l
  · exact cert_18_0
  · exact cert_18_1
  · exact cert_18_2
  · exact cert_18_3
  · exact cert_18_4
  · exact cert_18_5
  · exact cert_18_6
  · exact cert_18_7
  · exact cert_18_8
  · exact cert_18_9
  · exact cert_18_10
  · exact cert_18_11
  · exact cert_18_12
  · exact cert_18_13
  · exact cert_18_14
  · exact cert_18_15
  · exact cert_18_16
  · exact cert_18_17

private theorem degree19 (l : ℕ) (hl : l < 19) :
    ∃ r : List ℕ, r.length = 19-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 19 l r := by
  interval_cases l
  · exact cert_19_0
  · exact cert_19_1
  · exact cert_19_2
  · exact cert_19_3
  · exact cert_19_4
  · exact cert_19_5
  · exact cert_19_6
  · exact cert_19_7
  · exact cert_19_8
  · exact cert_19_9
  · exact cert_19_10
  · exact cert_19_11
  · exact cert_19_12
  · exact cert_19_13
  · exact cert_19_14
  · exact cert_19_15
  · exact cert_19_16
  · exact cert_19_17
  · exact cert_19_18

private theorem degree20 (l : ℕ) (hl : l < 20) :
    ∃ r : List ℕ, r.length = 20-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 20 l r := by
  interval_cases l
  · exact cert_20_0
  · exact cert_20_1
  · exact cert_20_2
  · exact cert_20_3
  · exact cert_20_4
  · exact cert_20_5
  · exact cert_20_6
  · exact cert_20_7
  · exact cert_20_8
  · exact cert_20_9
  · exact cert_20_10
  · exact cert_20_11
  · exact cert_20_12
  · exact cert_20_13
  · exact cert_20_14
  · exact cert_20_15
  · exact cert_20_16
  · exact cert_20_17
  · exact cert_20_18
  · exact cert_20_19

private theorem degree21 (l : ℕ) (hl : l < 21) :
    ∃ r : List ℕ, r.length = 21-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 21 l r := by
  interval_cases l
  · exact cert_21_0
  · exact cert_21_1
  · exact cert_21_2
  · exact cert_21_3
  · exact cert_21_4
  · exact cert_21_5
  · exact cert_21_6
  · exact cert_21_7
  · exact cert_21_8
  · exact cert_21_9
  · exact cert_21_10
  · exact cert_21_11
  · exact cert_21_12
  · exact cert_21_13
  · exact cert_21_14
  · exact cert_21_15
  · exact cert_21_16
  · exact cert_21_17
  · exact cert_21_18
  · exact cert_21_19
  · exact cert_21_20

private theorem degree22 (l : ℕ) (hl : l < 22) :
    ∃ r : List ℕ, r.length = 22-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 22 l r := by
  interval_cases l
  · exact cert_22_0
  · exact cert_22_1
  · exact cert_22_2
  · exact cert_22_3
  · exact cert_22_4
  · exact cert_22_5
  · exact cert_22_6
  · exact cert_22_7
  · exact cert_22_8
  · exact cert_22_9
  · exact cert_22_10
  · exact cert_22_11
  · exact cert_22_12
  · exact cert_22_13
  · exact cert_22_14
  · exact cert_22_15
  · exact cert_22_16
  · exact cert_22_17
  · exact cert_22_18
  · exact cert_22_19
  · exact cert_22_20
  · exact cert_22_21

private theorem degree23 (l : ℕ) (hl : l < 23) :
    ∃ r : List ℕ, r.length = 23-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 23 l r := by
  interval_cases l
  · exact cert_23_0
  · exact cert_23_1
  · exact cert_23_2
  · exact cert_23_3
  · exact cert_23_4
  · exact cert_23_5
  · exact cert_23_6
  · exact cert_23_7
  · exact cert_23_8
  · exact cert_23_9
  · exact cert_23_10
  · exact cert_23_11
  · exact cert_23_12
  · exact cert_23_13
  · exact cert_23_14
  · exact cert_23_15
  · exact cert_23_16
  · exact cert_23_17
  · exact cert_23_18
  · exact cert_23_19
  · exact cert_23_20
  · exact cert_23_21
  · exact cert_23_22

private theorem degree24 (l : ℕ) (hl : l < 24) :
    ∃ r : List ℕ, r.length = 24-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 24 l r := by
  interval_cases l
  · exact cert_24_0
  · exact cert_24_1
  · exact cert_24_2
  · exact cert_24_3
  · exact cert_24_4
  · exact cert_24_5
  · exact cert_24_6
  · exact cert_24_7
  · exact cert_24_8
  · exact cert_24_9
  · exact cert_24_10
  · exact cert_24_11
  · exact cert_24_12
  · exact cert_24_13
  · exact cert_24_14
  · exact cert_24_15
  · exact cert_24_16
  · exact cert_24_17
  · exact cert_24_18
  · exact cert_24_19
  · exact cert_24_20
  · exact cert_24_21
  · exact cert_24_22
  · exact cert_24_23

private theorem degree25 (l : ℕ) (hl : l < 25) :
    ∃ r : List ℕ, r.length = 25-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 25 l r := by
  interval_cases l
  · exact cert_25_0
  · exact cert_25_1
  · exact cert_25_2
  · exact cert_25_3
  · exact cert_25_4
  · exact cert_25_5
  · exact cert_25_6
  · exact cert_25_7
  · exact cert_25_8
  · exact cert_25_9
  · exact cert_25_10
  · exact cert_25_11
  · exact cert_25_12
  · exact cert_25_13
  · exact cert_25_14
  · exact cert_25_15
  · exact cert_25_16
  · exact cert_25_17
  · exact cert_25_18
  · exact cert_25_19
  · exact cert_25_20
  · exact cert_25_21
  · exact cert_25_22
  · exact cert_25_23
  · exact cert_25_24

private theorem degree26 (l : ℕ) (hl : l < 26) :
    ∃ r : List ℕ, r.length = 26-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 26 l r := by
  interval_cases l
  · exact cert_26_0
  · exact cert_26_1
  · exact cert_26_2
  · exact cert_26_3
  · exact cert_26_4
  · exact cert_26_5
  · exact cert_26_6
  · exact cert_26_7
  · exact cert_26_8
  · exact cert_26_9
  · exact cert_26_10
  · exact cert_26_11
  · exact cert_26_12
  · exact cert_26_13
  · exact cert_26_14
  · exact cert_26_15
  · exact cert_26_16
  · exact cert_26_17
  · exact cert_26_18
  · exact cert_26_19
  · exact cert_26_20
  · exact cert_26_21
  · exact cert_26_22
  · exact cert_26_23
  · exact cert_26_24
  · exact cert_26_25

private theorem degree27 (l : ℕ) (hl : l < 27) :
    ∃ r : List ℕ, r.length = 27-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 27 l r := by
  interval_cases l
  · exact cert_27_0
  · exact cert_27_1
  · exact cert_27_2
  · exact cert_27_3
  · exact cert_27_4
  · exact cert_27_5
  · exact cert_27_6
  · exact cert_27_7
  · exact cert_27_8
  · exact cert_27_9
  · exact cert_27_10
  · exact cert_27_11
  · exact cert_27_12
  · exact cert_27_13
  · exact cert_27_14
  · exact cert_27_15
  · exact cert_27_16
  · exact cert_27_17
  · exact cert_27_18
  · exact cert_27_19
  · exact cert_27_20
  · exact cert_27_21
  · exact cert_27_22
  · exact cert_27_23
  · exact cert_27_24
  · exact cert_27_25
  · exact cert_27_26

private theorem degree28 (l : ℕ) (hl : l < 28) :
    ∃ r : List ℕ, r.length = 28-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 28 l r := by
  interval_cases l
  · exact cert_28_0
  · exact cert_28_1
  · exact cert_28_2
  · exact cert_28_3
  · exact cert_28_4
  · exact cert_28_5
  · exact cert_28_6
  · exact cert_28_7
  · exact cert_28_8
  · exact cert_28_9
  · exact cert_28_10
  · exact cert_28_11
  · exact cert_28_12
  · exact cert_28_13
  · exact cert_28_14
  · exact cert_28_15
  · exact cert_28_16
  · exact cert_28_17
  · exact cert_28_18
  · exact cert_28_19
  · exact cert_28_20
  · exact cert_28_21
  · exact cert_28_22
  · exact cert_28_23
  · exact cert_28_24
  · exact cert_28_25
  · exact cert_28_26
  · exact cert_28_27

private theorem degree29 (l : ℕ) (hl : l < 29) :
    ∃ r : List ℕ, r.length = 29-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 29 l r := by
  interval_cases l
  · exact cert_29_0
  · exact cert_29_1
  · exact cert_29_2
  · exact cert_29_3
  · exact cert_29_4
  · exact cert_29_5
  · exact cert_29_6
  · exact cert_29_7
  · exact cert_29_8
  · exact cert_29_9
  · exact cert_29_10
  · exact cert_29_11
  · exact cert_29_12
  · exact cert_29_13
  · exact cert_29_14
  · exact cert_29_15
  · exact cert_29_16
  · exact cert_29_17
  · exact cert_29_18
  · exact cert_29_19
  · exact cert_29_20
  · exact cert_29_21
  · exact cert_29_22
  · exact cert_29_23
  · exact cert_29_24
  · exact cert_29_25
  · exact cert_29_26
  · exact cert_29_27
  · exact cert_29_28

private theorem degree30 (l : ℕ) (hl : l < 30) :
    ∃ r : List ℕ, r.length = 30-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 30 l r := by
  interval_cases l
  · exact cert_30_0
  · exact cert_30_1
  · exact cert_30_2
  · exact cert_30_3
  · exact cert_30_4
  · exact cert_30_5
  · exact cert_30_6
  · exact cert_30_7
  · exact cert_30_8
  · exact cert_30_9
  · exact cert_30_10
  · exact cert_30_11
  · exact cert_30_12
  · exact cert_30_13
  · exact cert_30_14
  · exact cert_30_15
  · exact cert_30_16
  · exact cert_30_17
  · exact cert_30_18
  · exact cert_30_19
  · exact cert_30_20
  · exact cert_30_21
  · exact cert_30_22
  · exact cert_30_23
  · exact cert_30_24
  · exact cert_30_25
  · exact cert_30_26
  · exact cert_30_27
  · exact cert_30_28
  · exact cert_30_29

private theorem degree31 (l : ℕ) (hl : l < 31) :
    ∃ r : List ℕ, r.length = 31-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 31 l r := by
  interval_cases l
  · exact cert_31_0
  · exact cert_31_1
  · exact cert_31_2
  · exact cert_31_3
  · exact cert_31_4
  · exact cert_31_5
  · exact cert_31_6
  · exact cert_31_7
  · exact cert_31_8
  · exact cert_31_9
  · exact cert_31_10
  · exact cert_31_11
  · exact cert_31_12
  · exact cert_31_13
  · exact cert_31_14
  · exact cert_31_15
  · exact cert_31_16
  · exact cert_31_17
  · exact cert_31_18
  · exact cert_31_19
  · exact cert_31_20
  · exact cert_31_21
  · exact cert_31_22
  · exact cert_31_23
  · exact cert_31_24
  · exact cert_31_25
  · exact cert_31_26
  · exact cert_31_27
  · exact cert_31_28
  · exact cert_31_29
  · exact cert_31_30

private theorem degree32 (l : ℕ) (hl : l < 32) :
    ∃ r : List ℕ, r.length = 32-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 32 l r := by
  interval_cases l
  · exact cert_32_0
  · exact cert_32_1
  · exact cert_32_2
  · exact cert_32_3
  · exact cert_32_4
  · exact cert_32_5
  · exact cert_32_6
  · exact cert_32_7
  · exact cert_32_8
  · exact cert_32_9
  · exact cert_32_10
  · exact cert_32_11
  · exact cert_32_12
  · exact cert_32_13
  · exact cert_32_14
  · exact cert_32_15
  · exact cert_32_16
  · exact cert_32_17
  · exact cert_32_18
  · exact cert_32_19
  · exact cert_32_20
  · exact cert_32_21
  · exact cert_32_22
  · exact cert_32_23
  · exact cert_32_24
  · exact cert_32_25
  · exact cert_32_26
  · exact cert_32_27
  · exact cert_32_28
  · exact cert_32_29
  · exact cert_32_30
  · exact cert_32_31

private theorem degree33 (l : ℕ) (hl : l < 33) :
    ∃ r : List ℕ, r.length = 33-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 33 l r := by
  interval_cases l
  · exact cert_33_0
  · exact cert_33_1
  · exact cert_33_2
  · exact cert_33_3
  · exact cert_33_4
  · exact cert_33_5
  · exact cert_33_6
  · exact cert_33_7
  · exact cert_33_8
  · exact cert_33_9
  · exact cert_33_10
  · exact cert_33_11
  · exact cert_33_12
  · exact cert_33_13
  · exact cert_33_14
  · exact cert_33_15
  · exact cert_33_16
  · exact cert_33_17
  · exact cert_33_18
  · exact cert_33_19
  · exact cert_33_20
  · exact cert_33_21
  · exact cert_33_22
  · exact cert_33_23
  · exact cert_33_24
  · exact cert_33_25
  · exact cert_33_26
  · exact cert_33_27
  · exact cert_33_28
  · exact cert_33_29
  · exact cert_33_30
  · exact cert_33_31
  · exact cert_33_32

private theorem degree34 (l : ℕ) (hl : l < 34) :
    ∃ r : List ℕ, r.length = 34-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 34 l r := by
  interval_cases l
  · exact cert_34_0
  · exact cert_34_1
  · exact cert_34_2
  · exact cert_34_3
  · exact cert_34_4
  · exact cert_34_5
  · exact cert_34_6
  · exact cert_34_7
  · exact cert_34_8
  · exact cert_34_9
  · exact cert_34_10
  · exact cert_34_11
  · exact cert_34_12
  · exact cert_34_13
  · exact cert_34_14
  · exact cert_34_15
  · exact cert_34_16
  · exact cert_34_17
  · exact cert_34_18
  · exact cert_34_19
  · exact cert_34_20
  · exact cert_34_21
  · exact cert_34_22
  · exact cert_34_23
  · exact cert_34_24
  · exact cert_34_25
  · exact cert_34_26
  · exact cert_34_27
  · exact cert_34_28
  · exact cert_34_29
  · exact cert_34_30
  · exact cert_34_31
  · exact cert_34_32
  · exact cert_34_33

private theorem degree35 (l : ℕ) (hl : l < 35) :
    ∃ r : List ℕ, r.length = 35-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 35 l r := by
  interval_cases l
  · exact cert_35_0
  · exact cert_35_1
  · exact cert_35_2
  · exact cert_35_3
  · exact cert_35_4
  · exact cert_35_5
  · exact cert_35_6
  · exact cert_35_7
  · exact cert_35_8
  · exact cert_35_9
  · exact cert_35_10
  · exact cert_35_11
  · exact cert_35_12
  · exact cert_35_13
  · exact cert_35_14
  · exact cert_35_15
  · exact cert_35_16
  · exact cert_35_17
  · exact cert_35_18
  · exact cert_35_19
  · exact cert_35_20
  · exact cert_35_21
  · exact cert_35_22
  · exact cert_35_23
  · exact cert_35_24
  · exact cert_35_25
  · exact cert_35_26
  · exact cert_35_27
  · exact cert_35_28
  · exact cert_35_29
  · exact cert_35_30
  · exact cert_35_31
  · exact cert_35_32
  · exact cert_35_33
  · exact cert_35_34

private theorem degree36 (l : ℕ) (hl : l < 36) :
    ∃ r : List ℕ, r.length = 36-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 36 l r := by
  interval_cases l
  · exact cert_36_0
  · exact cert_36_1
  · exact cert_36_2
  · exact cert_36_3
  · exact cert_36_4
  · exact cert_36_5
  · exact cert_36_6
  · exact cert_36_7
  · exact cert_36_8
  · exact cert_36_9
  · exact cert_36_10
  · exact cert_36_11
  · exact cert_36_12
  · exact cert_36_13
  · exact cert_36_14
  · exact cert_36_15
  · exact cert_36_16
  · exact cert_36_17
  · exact cert_36_18
  · exact cert_36_19
  · exact cert_36_20
  · exact cert_36_21
  · exact cert_36_22
  · exact cert_36_23
  · exact cert_36_24
  · exact cert_36_25
  · exact cert_36_26
  · exact cert_36_27
  · exact cert_36_28
  · exact cert_36_29
  · exact cert_36_30
  · exact cert_36_31
  · exact cert_36_32
  · exact cert_36_33
  · exact cert_36_34
  · exact cert_36_35

private theorem degree37 (l : ℕ) (hl : l < 37) :
    ∃ r : List ℕ, r.length = 37-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 37 l r := by
  interval_cases l
  · exact cert_37_0
  · exact cert_37_1
  · exact cert_37_2
  · exact cert_37_3
  · exact cert_37_4
  · exact cert_37_5
  · exact cert_37_6
  · exact cert_37_7
  · exact cert_37_8
  · exact cert_37_9
  · exact cert_37_10
  · exact cert_37_11
  · exact cert_37_12
  · exact cert_37_13
  · exact cert_37_14
  · exact cert_37_15
  · exact cert_37_16
  · exact cert_37_17
  · exact cert_37_18
  · exact cert_37_19
  · exact cert_37_20
  · exact cert_37_21
  · exact cert_37_22
  · exact cert_37_23
  · exact cert_37_24
  · exact cert_37_25
  · exact cert_37_26
  · exact cert_37_27
  · exact cert_37_28
  · exact cert_37_29
  · exact cert_37_30
  · exact cert_37_31
  · exact cert_37_32
  · exact cert_37_33
  · exact cert_37_34
  · exact cert_37_35
  · exact cert_37_36

private theorem degree38 (l : ℕ) (hl : l < 38) :
    ∃ r : List ℕ, r.length = 38-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 38 l r := by
  interval_cases l
  · exact cert_38_0
  · exact cert_38_1
  · exact cert_38_2
  · exact cert_38_3
  · exact cert_38_4
  · exact cert_38_5
  · exact cert_38_6
  · exact cert_38_7
  · exact cert_38_8
  · exact cert_38_9
  · exact cert_38_10
  · exact cert_38_11
  · exact cert_38_12
  · exact cert_38_13
  · exact cert_38_14
  · exact cert_38_15
  · exact cert_38_16
  · exact cert_38_17
  · exact cert_38_18
  · exact cert_38_19
  · exact cert_38_20
  · exact cert_38_21
  · exact cert_38_22
  · exact cert_38_23
  · exact cert_38_24
  · exact cert_38_25
  · exact cert_38_26
  · exact cert_38_27
  · exact cert_38_28
  · exact cert_38_29
  · exact cert_38_30
  · exact cert_38_31
  · exact cert_38_32
  · exact cert_38_33
  · exact cert_38_34
  · exact cert_38_35
  · exact cert_38_36
  · exact cert_38_37

private theorem degree39 (l : ℕ) (hl : l < 39) :
    ∃ r : List ℕ, r.length = 39-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium 39 l r := by
  interval_cases l
  · exact cert_39_0
  · exact cert_39_1
  · exact cert_39_2
  · exact cert_39_3
  · exact cert_39_4
  · exact cert_39_5
  · exact cert_39_6
  · exact cert_39_7
  · exact cert_39_8
  · exact cert_39_9
  · exact cert_39_10
  · exact cert_39_11
  · exact cert_39_12
  · exact cert_39_13
  · exact cert_39_14
  · exact cert_39_15
  · exact cert_39_16
  · exact cert_39_17
  · exact cert_39_18
  · exact cert_39_19
  · exact cert_39_20
  · exact cert_39_21
  · exact cert_39_22
  · exact cert_39_23
  · exact cert_39_24
  · exact cert_39_25
  · exact cert_39_26
  · exact cert_39_27
  · exact cert_39_28
  · exact cert_39_29
  · exact cert_39_30
  · exact cert_39_31
  · exact cert_39_32
  · exact cert_39_33
  · exact cert_39_34
  · exact cert_39_35
  · exact cert_39_36
  · exact cert_39_37
  · exact cert_39_38

private theorem fourTermMargins (d l : ℕ) (hd : 9 ≤ d) (hd' : d < 40) (hl : l < d) :
    ∃ r : List ℕ, r.length = d-l ∧ r.toFinset ⊆ mediumDegrees ∧ 0 < concreteMedium d l r := by
  interval_cases d
  · exact degree9 l hl
  · exact degree10 l hl
  · exact degree11 l hl
  · exact degree12 l hl
  · exact degree13 l hl
  · exact degree14 l hl
  · exact degree15 l hl
  · exact degree16 l hl
  · exact degree17 l hl
  · exact degree18 l hl
  · exact degree19 l hl
  · exact degree20 l hl
  · exact degree21 l hl
  · exact degree22 l hl
  · exact degree23 l hl
  · exact degree24 l hl
  · exact degree25 l hl
  · exact degree26 l hl
  · exact degree27 l hl
  · exact degree28 l hl
  · exact degree29 l hl
  · exact degree30 l hl
  · exact degree31 l hl
  · exact degree32 l hl
  · exact degree33 l hl
  · exact degree34 l hl
  · exact degree35 l hl
  · exact degree36 l hl
  · exact degree37 l hl
  · exact degree38 l hl
  · exact degree39 l hl

theorem checkedMediumCertificate : MediumProfileCertificate concreteTable := by
  intro d l hd hd' hl
  obtain ⟨ref,hlen,href,hpos⟩ := fourTermMargins d l hd hd' hl
  refine ⟨ref,hlen,href,?_⟩
  unfold concreteMedium at hpos
  rw [fastMediumMargin_spec sharpRat (fastCost d) d l ref (by omega) hd' hlen href] at hpos
  have hc : fastCost d = degreePotential concreteTable d := funext (fastCost_spec d)
  rwa [hc] at hpos

#print axioms checkedMediumCertificate
end KiwiLean.AuditC3
