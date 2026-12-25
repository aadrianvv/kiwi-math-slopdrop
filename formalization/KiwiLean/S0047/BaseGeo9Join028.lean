import KiwiLean.S0047.BaseGeo9Join027
import KiwiLean.S0047.BaseGeo9Part035
import KiwiLean.S0047.BaseGeo9Part036
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_4933 : Cover := .fork 0 12 bb9_4934 bb9_4949
theorem cbb9_4933 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 8) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) bb9_4933=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4934,cbb9_4949⟩
def bb9_4905 : Cover := .fork 1 7 bb9_4906 bb9_4933
theorem cbb9_4905 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) bb9_4905=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4906,cbb9_4933⟩
def bb9_4960 : Cover := .fork 2 6 bb9_4961 bb9_4964
theorem cbb9_4960 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 6 2) 0 12) 0 11) 2 7) bb9_4960=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4961,cbb9_4964⟩
def bb9_4959 : Cover := .fork 2 7 bb9_4960 bb9_4967
theorem cbb9_4959 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 6 2) 0 12) 0 11) bb9_4959=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4960,cbb9_4967⟩
def bb9_4958 : Cover := .fork 0 11 bb9_4959 bb9_4968
theorem cbb9_4958 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 6 2) 0 12) bb9_4958=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4959,cbb9_4968⟩
def bb9_4957 : Cover := .fork 0 12 bb9_4958 bb9_4971
theorem cbb9_4957 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 6 2) bb9_4957=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4958,cbb9_4971⟩
def bb9_4974 : Cover := .fork 0 12 bb9_4975 bb9_4980
theorem cbb9_4974 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 9) 6 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 9) 2 6) bb9_4974=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4975,cbb9_4980⟩
def bb9_4973 : Cover := .fork 2 6 bb9_4974 bb9_4981
theorem cbb9_4973 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 9) 6 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 9) bb9_4973=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4974,cbb9_4981⟩
def bb9_4972 : Cover := .fork 1 9 bb9_4973 bb9_4982
theorem cbb9_4972 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 9) 6 3) (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) bb9_4972=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4973,cbb9_4982⟩
def bb9_4956 : Cover := .fork 6 2 bb9_4957 bb9_4972
theorem cbb9_4956 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 9) (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) bb9_4956=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4957,cbb9_4972⟩
def bb9_4904 : Cover := .fork 1 8 bb9_4905 bb9_4956
theorem cbb9_4904 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) bb9_4904=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4905,cbb9_4956⟩
def bb9_4987 : Cover := .fork 0 11 bb9_4988 bb9_4993
theorem cbb9_4987 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 6 2) 2 6) 3 5) 0 12) bb9_4987=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4988,cbb9_4993⟩
def bb9_4986 : Cover := .fork 0 12 bb9_4987 bb9_4998
theorem cbb9_4986 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 6 2) 2 6) 3 5) bb9_4986=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4987,cbb9_4998⟩
def bb9_4999 : Cover := .fork 1 7 bb9_5000 bb9_5005
theorem cbb9_4999 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) 3 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 6 2) 2 6) bb9_4999=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5000,cbb9_5005⟩
def bb9_4985 : Cover := .fork 3 5 bb9_4986 bb9_4999
theorem cbb9_4985 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 6 2) 2 6) bb9_4985=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4986,cbb9_4999⟩
def bb9_5007 : Cover := .fork 0 11 bb9_5008 bb9_5013
theorem cbb9_5007 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) 2 7) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 6 2) 3 5) bb9_5007=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5008,cbb9_5013⟩
def bb9_5006 : Cover := .fork 3 5 bb9_5007 bb9_5014
theorem cbb9_5006 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) 2 7) (upperCut (upperCut (fun _=>tri 9) 8 1) 6 2) bb9_5006=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5007,cbb9_5014⟩
def bb9_4984 : Cover := .fork 2 6 bb9_4985 bb9_5006
theorem cbb9_4984 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) (upperCut (upperCut (fun _=>tri 9) 8 1) 6 2) bb9_4984=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4985,cbb9_5006⟩
def bb9_5017 : Cover := .fork 5 3 bb9_5018 bb9_5023
theorem cbb9_5017 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) 6 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 0 11) 2 6) bb9_5017=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5018,cbb9_5023⟩
def bb9_5016 : Cover := .fork 2 6 bb9_5017 bb9_5024
theorem cbb9_5016 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) 6 3) (upperCut (upperCut (fun _=>tri 9) 8 1) 0 11) bb9_5016=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5017,cbb9_5024⟩
def bb9_5015 : Cover := .fork 0 11 bb9_5016 bb9_5025
theorem cbb9_5015 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) 6 3) (upperCut (fun _=>tri 9) 8 1) bb9_5015=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5016,cbb9_5025⟩
def bb9_4983 : Cover := .fork 6 2 bb9_4984 bb9_5015
theorem cbb9_4983 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) (upperCut (fun _=>tri 9) 8 1) bb9_4983=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4984,cbb9_5015⟩
def bb9_4903 : Cover := .fork 3 4 bb9_4904 bb9_4983
theorem cbb9_4903 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) (upperCut (fun _=>tri 9) 8 1) bb9_4903=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4904,cbb9_4983⟩
def bb9_4823 : Cover := .fork 2 5 bb9_4824 bb9_4903
theorem cbb9_4823 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) (upperCut (fun _=>tri 9) 8 1) bb9_4823=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4824,cbb9_4903⟩
def bb9_4721 : Cover := .fork 5 2 bb9_4722 bb9_4823
theorem cbb9_4721 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) (upperCut (fun _=>tri 9) 8 1) bb9_4721=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4722,cbb9_4823⟩
def bb9_5033 : Cover := .fork 15 0 bb9_5034 bb9_5039
theorem cbb9_5033 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 6 2) 0 11) 4 3) bb9_5033=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5034,cbb9_5039⟩
def bb9_5032 : Cover := .fork 4 3 bb9_5033 bb9_5044
theorem cbb9_5032 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 6 2) 0 11) bb9_5032=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5033,cbb9_5044⟩
def bb9_5049 : Cover := .fork 4 2 bb9_5050 bb9_5053
theorem cbb9_5049 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 6 2) 3 4) 3 3) bb9_5049=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5050,cbb9_5053⟩
def bb9_5056 : Cover := .fork 2 5 bb9_5057 bb9_5060
theorem cbb9_5056 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 12) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 6 2) 3 4) bb9_5056=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5057,cbb9_5060⟩
def bb9_5048 : Cover := .fork 3 3 bb9_5049 bb9_5056
theorem cbb9_5048 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 6 2) 3 4) bb9_5048=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5049,cbb9_5056⟩
def bb9_5063 : Cover := .fork 5 2 bb9_5064 bb9_5069
theorem cbb9_5063 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 12) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 6 2) bb9_5063=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5064,cbb9_5069⟩
def bb9_5047 : Cover := .fork 3 4 bb9_5048 bb9_5063
theorem cbb9_5047 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 6 2) bb9_5047=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5048,cbb9_5063⟩
def bb9_5031 : Cover := .fork 0 11 bb9_5032 bb9_5047
theorem cbb9_5031 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 6 2) bb9_5031=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5032,cbb9_5047⟩
def bb9_5075 : Cover := .fork 4 3 bb9_5076 bb9_5081
theorem cbb9_5075 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 6 3) 10 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 7 2) bb9_5075=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5076,cbb9_5081⟩
def bb9_5082 : Cover := .fork 2 4 bb9_5083 bb9_5088
theorem cbb9_5082 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 6 3) 10 1) 7 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) bb9_5082=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5083,cbb9_5088⟩
def bb9_5074 : Cover := .fork 7 2 bb9_5075 bb9_5082
theorem cbb9_5074 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 6 3) 10 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) bb9_5074=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5075,cbb9_5082⟩
def bb9_5070 : Cover := .fork 10 0 bb9_5071 bb9_5074
theorem cbb9_5070 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 6 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) bb9_5070=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5071,cbb9_5074⟩
def bb9_5030 : Cover := .fork 6 2 bb9_5031 bb9_5070
theorem cbb9_5030 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) bb9_5030=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5031,cbb9_5070⟩
def bb9_5092 : Cover := .fork 10 0 bb9_5093 bb9_5096
theorem cbb9_5092 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 0 11) 4 3) 12 0) bb9_5092=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5093,cbb9_5096⟩
def bb9_5103 : Cover := .fork 2 4 bb9_5104 bb9_5109
theorem cbb9_5103 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 12 1) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 0 11) 4 3) bb9_5103=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5104,cbb9_5109⟩
def bb9_5099 : Cover := .fork 14 0 bb9_5100 bb9_5103
theorem cbb9_5099 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 0 11) 4 3) bb9_5099=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5100,cbb9_5103⟩
def bb9_5091 : Cover := .fork 12 0 bb9_5092 bb9_5099
theorem cbb9_5091 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 0 11) 4 3) bb9_5091=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5092,cbb9_5099⟩
def bb9_5111 : Cover := .fork 5 3 bb9_5112 bb9_5117
theorem cbb9_5111 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 0 11) 3 4) bb9_5111=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5112,cbb9_5117⟩
def bb9_5110 : Cover := .fork 3 4 bb9_5111 bb9_5118
theorem cbb9_5110 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 4 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 0 11) bb9_5110=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5111,cbb9_5118⟩
def bb9_5090 : Cover := .fork 4 3 bb9_5091 bb9_5110
theorem cbb9_5090 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 0 11) bb9_5090=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5091,cbb9_5110⟩

end
end KiwiLean.S0047.BaseCert
