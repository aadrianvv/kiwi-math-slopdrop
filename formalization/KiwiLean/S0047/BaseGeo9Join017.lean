import KiwiLean.S0047.BaseGeo9Join014
import KiwiLean.S0047.BaseGeo9Join015
import KiwiLean.S0047.BaseGeo9Join016
import KiwiLean.S0047.BaseGeo9Part021
import KiwiLean.S0047.BaseGeo9Part022
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_3021 : Cover := .fork 0 7 bb9_3022 bb9_3023
theorem cbb9_3021 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 13 2) 0 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) 1 3) 15 1) bb9_3021=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3022,cbb9_3023⟩
def bb9_3019 : Cover := .fork 0 5 bb9_3020 bb9_3021
theorem cbb9_3019 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 13 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) 1 3) 15 1) bb9_3019=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3020,cbb9_3021⟩
def bb9_3018 : Cover := .fork 15 1 bb9_3019 bb9_3030
theorem cbb9_3018 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 13 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) 1 3) bb9_3018=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3019,cbb9_3030⟩
def bb9_2998 : Cover := .fork 13 1 bb9_2999 bb9_3018
theorem cbb9_2998 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) 1 3) bb9_2998=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2999,cbb9_3018⟩
def bb9_3035 : Cover := .fork 1 4 bb9_3036 bb9_3041
theorem cbb9_3035 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 1 4) 22 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) 12 1) 4 2) bb9_3035=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3036,cbb9_3041⟩
def bb9_3034 : Cover := .fork 4 2 bb9_3035 bb9_3042
theorem cbb9_3034 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 1 4) 22 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) 12 1) bb9_3034=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3035,cbb9_3042⟩
def bb9_3032 : Cover := .fork 22 0 bb9_3033 bb9_3034
theorem cbb9_3032 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 1 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) 12 1) bb9_3032=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3033,cbb9_3034⟩
def bb9_3045 : Cover := .fork 1 4 bb9_3046 bb9_3051
theorem cbb9_3045 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 1 4) 12 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) 4 2) 14 1) bb9_3045=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3046,cbb9_3051⟩
def bb9_3044 : Cover := .fork 14 1 bb9_3045 bb9_3054
theorem cbb9_3044 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 1 4) 12 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) 4 2) bb9_3044=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3045,cbb9_3054⟩
def bb9_3057 : Cover := .fork 0 6 bb9_3058 bb9_3059
theorem cbb9_3057 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 1 4) 12 2) 4 3) 0 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) bb9_3057=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3058,cbb9_3059⟩
def bb9_3055 : Cover := .fork 0 5 bb9_3056 bb9_3057
theorem cbb9_3055 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 1 4) 12 2) 4 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) bb9_3055=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3056,cbb9_3057⟩
def bb9_3043 : Cover := .fork 4 2 bb9_3044 bb9_3055
theorem cbb9_3043 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 1 4) 12 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) bb9_3043=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3044,cbb9_3055⟩
def bb9_3031 : Cover := .fork 12 1 bb9_3032 bb9_3043
theorem cbb9_3031 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 1 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) bb9_3031=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3032,cbb9_3043⟩
def bb9_2997 : Cover := .fork 1 3 bb9_2998 bb9_3031
theorem cbb9_2997 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) bb9_2997=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2998,cbb9_3031⟩
def bb9_3066 : Cover := .fork 0 6 bb9_3067 bb9_3068
theorem cbb9_3066 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 2 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 3) 4 2) bb9_3066=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3067,cbb9_3068⟩
def bb9_3076 : Cover := .fork 5 2 bb9_3077 bb9_3080
theorem cbb9_3076 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 2 4) 4 3) 0 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 3) 1 4) bb9_3076=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3077,cbb9_3080⟩
def bb9_3074 : Cover := .fork 0 5 bb9_3075 bb9_3076
theorem cbb9_3074 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 2 4) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 3) 1 4) bb9_3074=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3075,cbb9_3076⟩
def bb9_3073 : Cover := .fork 1 4 bb9_3074 bb9_3085
theorem cbb9_3073 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 2 4) 4 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 3) bb9_3073=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3074,cbb9_3085⟩
def bb9_3065 : Cover := .fork 4 2 bb9_3066 bb9_3073
theorem cbb9_3065 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 2 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 3) bb9_3065=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3066,cbb9_3073⟩
def bb9_3093 : Cover := .fork 0 6 bb9_3094 bb9_3095
theorem cbb9_3093 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 2 4) 3 4) 0 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 1 4) bb9_3093=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3094,cbb9_3095⟩
def bb9_3091 : Cover := .fork 0 5 bb9_3092 bb9_3093
theorem cbb9_3091 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 2 4) 3 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 1 4) bb9_3091=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3092,cbb9_3093⟩
def bb9_3100 : Cover := .fork 11 1 bb9_3101 bb9_3106
theorem cbb9_3100 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 2 4) 3 4) 1 5) (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) bb9_3100=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3101,cbb9_3106⟩
def bb9_3090 : Cover := .fork 1 4 bb9_3091 bb9_3100
theorem cbb9_3090 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 2 4) 3 4) (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) bb9_3090=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3091,cbb9_3100⟩
def bb9_3064 : Cover := .fork 3 3 bb9_3065 bb9_3090
theorem cbb9_3064 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 2 4) (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) bb9_3064=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3065,cbb9_3090⟩
def bb9_2996 : Cover := .fork 2 3 bb9_2997 bb9_3064
theorem cbb9_2996 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) bb9_2996=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2997,cbb9_3064⟩
def bb9_2838 : Cover := .fork 3 2 bb9_2839 bb9_2996
theorem cbb9_2838 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) bb9_2838=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2839,cbb9_2996⟩
def bb9_2696 : Cover := .fork 19 0 bb9_2697 bb9_2838
theorem cbb9_2696 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) bb9_2696=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2697,cbb9_2838⟩
def bb9_2568 : Cover := .fork 10 1 bb9_2569 bb9_2696
theorem cbb9_2568 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 16 1) (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) bb9_2568=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2569,cbb9_2696⟩
def bb9_2318 : Cover := .fork 16 0 bb9_2319 bb9_2568
theorem cbb9_2318 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 7 2) (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) bb9_2318=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2319,cbb9_2568⟩
def bb9_3114 : Cover := .fork 9 2 bb9_3115 bb9_3116
theorem cbb9_3114 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 4 4) 0 9) 10 1) bb9_3114=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3115,cbb9_3116⟩
def bb9_3122 : Cover := .fork 0 6 bb9_3123 bb9_3128
theorem cbb9_3122 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 4 4) 0 9) 0 7) bb9_3122=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3123,cbb9_3128⟩
def bb9_3131 : Cover := .fork 0 8 bb9_3132 bb9_3135
theorem cbb9_3131 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 10 2) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 4 4) 0 9) bb9_3131=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3132,cbb9_3135⟩
def bb9_3121 : Cover := .fork 0 7 bb9_3122 bb9_3131
theorem cbb9_3121 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 4 4) 0 9) bb9_3121=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3122,cbb9_3131⟩
def bb9_3113 : Cover := .fork 10 1 bb9_3114 bb9_3121
theorem cbb9_3113 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 4 4) 0 9) bb9_3113=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3114,cbb9_3121⟩
def bb9_3139 : Cover := .fork 0 10 bb9_3140 bb9_3143
theorem cbb9_3139 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 4 4) 1 5) bb9_3139=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3140,cbb9_3143⟩
def bb9_3138 : Cover := .fork 1 5 bb9_3139 bb9_3146
theorem cbb9_3138 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 4 4) bb9_3138=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3139,cbb9_3146⟩
def bb9_3112 : Cover := .fork 0 9 bb9_3113 bb9_3138
theorem cbb9_3112 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 4 4) bb9_3112=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3113,cbb9_3138⟩
def bb9_3150 : Cover := .fork 1 5 bb9_3151 bb9_3156
theorem cbb9_3150 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 4 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 10 0) bb9_3150=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3151,cbb9_3156⟩
def bb9_3159 : Cover := .fork 9 1 bb9_3160 bb9_3161
theorem cbb9_3159 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 4 5) 10 1) 5 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) bb9_3159=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3160,cbb9_3161⟩
def bb9_3157 : Cover := .fork 5 4 bb9_3158 bb9_3159
theorem cbb9_3157 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 4 5) 10 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) bb9_3157=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3158,cbb9_3159⟩
def bb9_3149 : Cover := .fork 10 0 bb9_3150 bb9_3157
theorem cbb9_3149 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 4 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) bb9_3149=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3150,cbb9_3157⟩
def bb9_3111 : Cover := .fork 4 4 bb9_3112 bb9_3149
theorem cbb9_3111 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) bb9_3111=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3112,cbb9_3149⟩
def bb9_3174 : Cover := .fork 3 5 bb9_3175 bb9_3178
theorem cbb9_3174 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 2 6) 6 4) 7 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 0 7) 0 6) bb9_3174=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3175,cbb9_3178⟩
def bb9_3170 : Cover := .fork 7 3 bb9_3171 bb9_3174
theorem cbb9_3170 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 2 6) 6 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 0 7) 0 6) bb9_3170=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3171,cbb9_3174⟩
def bb9_3169 : Cover := .fork 0 6 bb9_3170 bb9_3181
theorem cbb9_3169 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 2 6) 6 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 0 7) bb9_3169=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3170,cbb9_3181⟩

end
end KiwiLean.S0047.BaseCert
