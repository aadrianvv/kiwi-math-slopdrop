import KiwiLean.S0047.BaseGeo9Join015
import KiwiLean.S0047.BaseGeo9Part020
import KiwiLean.S0047.BaseGeo9Part021
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_2847 : Cover := .fork 1 2 bb9_2848 bb9_2857
theorem cbb9_2847 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 23 1) 0 7) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 13 1) 1 3) bb9_2847=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2848,cbb9_2857⟩
def bb9_2845 : Cover := .fork 0 8 bb9_2846 bb9_2847
theorem cbb9_2845 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 23 1) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 13 1) 1 3) bb9_2845=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2846,cbb9_2847⟩
def bb9_2843 : Cover := .fork 0 6 bb9_2844 bb9_2845
theorem cbb9_2843 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 23 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 13 1) 1 3) bb9_2843=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2844,cbb9_2845⟩
def bb9_2878 : Cover := .fork 0 8 bb9_2879 bb9_2880
theorem cbb9_2878 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 23 1) 1 4) 0 6) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 13 1) 1 4) 2 2) bb9_2878=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2879,cbb9_2880⟩
def bb9_2876 : Cover := .fork 0 7 bb9_2877 bb9_2878
theorem cbb9_2876 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 23 1) 1 4) 0 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 13 1) 1 4) 2 2) bb9_2876=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2877,cbb9_2878⟩
def bb9_2875 : Cover := .fork 2 2 bb9_2876 bb9_2885
theorem cbb9_2875 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 23 1) 1 4) 0 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 13 1) 1 4) bb9_2875=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2876,cbb9_2885⟩
def bb9_2873 : Cover := .fork 0 5 bb9_2874 bb9_2875
theorem cbb9_2873 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 23 1) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 13 1) 1 4) bb9_2873=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2874,cbb9_2875⟩
def bb9_2890 : Cover := .fork 11 1 bb9_2891 bb9_2896
theorem cbb9_2890 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 23 1) 1 4) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 13 1) bb9_2890=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2891,cbb9_2896⟩
def bb9_2872 : Cover := .fork 1 4 bb9_2873 bb9_2890
theorem cbb9_2872 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 23 1) 1 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 13 1) bb9_2872=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2873,cbb9_2890⟩
def bb9_2842 : Cover := .fork 1 3 bb9_2843 bb9_2872
theorem cbb9_2842 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 23 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 13 1) bb9_2842=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2843,cbb9_2872⟩
def bb9_2840 : Cover := .fork 23 0 bb9_2841 bb9_2842
theorem cbb9_2840 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 13 1) bb9_2840=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2841,cbb9_2842⟩
def bb9_2905 : Cover := .fork 14 1 bb9_2906 bb9_2911
theorem cbb9_2905 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 0 6) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 3) 15 1) 0 10) 0 9) bb9_2905=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2906,cbb9_2911⟩
def bb9_2916 : Cover := .fork 14 1 bb9_2917 bb9_2920
theorem cbb9_2916 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 0 6) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 3) 15 1) 0 10) bb9_2916=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2917,cbb9_2920⟩
def bb9_2904 : Cover := .fork 0 9 bb9_2905 bb9_2916
theorem cbb9_2904 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 0 6) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 3) 15 1) 0 10) bb9_2904=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2905,cbb9_2916⟩
def bb9_2903 : Cover := .fork 0 10 bb9_2904 bb9_2923
theorem cbb9_2903 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 0 6) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 3) 15 1) bb9_2903=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2904,cbb9_2923⟩
def bb9_2901 : Cover := .fork 0 8 bb9_2902 bb9_2903
theorem cbb9_2901 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 0 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 3) 15 1) bb9_2901=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2902,cbb9_2903⟩
def bb9_2933 : Cover := .fork 0 9 bb9_2934 bb9_2939
theorem cbb9_2933 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 0 6) 15 2) 0 8) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 3) 1 2) bb9_2933=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2934,cbb9_2939⟩
def bb9_2931 : Cover := .fork 0 8 bb9_2932 bb9_2933
theorem cbb9_2931 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 0 6) 15 2) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 3) 1 2) bb9_2931=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2932,cbb9_2933⟩
def bb9_2929 : Cover := .fork 0 7 bb9_2930 bb9_2931
theorem cbb9_2929 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 0 6) 15 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 3) 1 2) bb9_2929=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2930,cbb9_2931⟩
def bb9_2943 : Cover := .fork 0 8 bb9_2944 bb9_2945
theorem cbb9_2943 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 0 6) 15 2) 1 3) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 3) 2 2) bb9_2943=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2944,cbb9_2945⟩
def bb9_2941 : Cover := .fork 0 7 bb9_2942 bb9_2943
theorem cbb9_2941 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 0 6) 15 2) 1 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 3) 2 2) bb9_2941=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2942,cbb9_2943⟩
def bb9_2950 : Cover := .fork 0 6 bb9_2951 bb9_2952
theorem cbb9_2950 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 0 6) 15 2) 1 3) 2 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 3) bb9_2950=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2951,cbb9_2952⟩
def bb9_2940 : Cover := .fork 2 2 bb9_2941 bb9_2950
theorem cbb9_2940 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 0 6) 15 2) 1 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 3) bb9_2940=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2941,cbb9_2950⟩
def bb9_2928 : Cover := .fork 1 2 bb9_2929 bb9_2940
theorem cbb9_2928 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 0 6) 15 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 3) bb9_2928=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2929,cbb9_2940⟩
def bb9_2900 : Cover := .fork 15 1 bb9_2901 bb9_2928
theorem cbb9_2900 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 0 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 3) bb9_2900=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2901,cbb9_2928⟩
def bb9_2898 : Cover := .fork 0 5 bb9_2899 bb9_2900
theorem cbb9_2898 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 3) bb9_2898=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2899,cbb9_2900⟩
def bb9_2963 : Cover := .fork 0 9 bb9_2964 bb9_2969
theorem cbb9_2963 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 1 4) 0 7) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 4) 15 1) bb9_2963=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2964,cbb9_2969⟩
def bb9_2961 : Cover := .fork 0 8 bb9_2962 bb9_2963
theorem cbb9_2961 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 1 4) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 4) 15 1) bb9_2961=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2962,cbb9_2963⟩
def bb9_2959 : Cover := .fork 0 6 bb9_2960 bb9_2961
theorem cbb9_2959 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 4) 15 1) bb9_2959=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2960,cbb9_2961⟩
def bb9_2973 : Cover := .fork 0 6 bb9_2974 bb9_2975
theorem cbb9_2973 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 1 4) 15 2) 0 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 4) 2 2) bb9_2973=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2974,cbb9_2975⟩
def bb9_2971 : Cover := .fork 0 5 bb9_2972 bb9_2973
theorem cbb9_2971 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 1 4) 15 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 4) 2 2) bb9_2971=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2972,cbb9_2973⟩
def bb9_2970 : Cover := .fork 2 2 bb9_2971 bb9_2980
theorem cbb9_2970 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 1 4) 15 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 4) bb9_2970=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2971,cbb9_2980⟩
def bb9_2958 : Cover := .fork 15 1 bb9_2959 bb9_2970
theorem cbb9_2958 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 1 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 1 4) bb9_2958=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2959,cbb9_2970⟩
def bb9_2982 : Cover := .fork 0 6 bb9_2983 bb9_2984
theorem cbb9_2982 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 1 4) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 2 2) bb9_2982=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2983,cbb9_2984⟩
def bb9_2989 : Cover := .fork 2 3 bb9_2990 bb9_2995
theorem cbb9_2989 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 1 4) 1 5) 2 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) bb9_2989=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2990,cbb9_2995⟩
def bb9_2981 : Cover := .fork 2 2 bb9_2982 bb9_2989
theorem cbb9_2981 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 1 4) 1 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) bb9_2981=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2982,cbb9_2989⟩
def bb9_2957 : Cover := .fork 1 4 bb9_2958 bb9_2981
theorem cbb9_2957 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) 1 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) bb9_2957=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2958,cbb9_2981⟩
def bb9_2897 : Cover := .fork 1 3 bb9_2898 bb9_2957
theorem cbb9_2897 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 13 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) bb9_2897=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2898,cbb9_2957⟩
def bb9_2839 : Cover := .fork 13 1 bb9_2840 bb9_2897
theorem cbb9_2839 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) bb9_2839=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2840,cbb9_2897⟩
def bb9_3004 : Cover := .fork 0 10 bb9_3005 bb9_3010
theorem cbb9_3004 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 0 7) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) 1 3) 13 1) 4 2) bb9_3004=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3005,cbb9_3010⟩
def bb9_3011 : Cover := .fork 11 1 bb9_3012 bb9_3013
theorem cbb9_3011 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 0 7) 0 9) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) 1 3) 13 1) bb9_3011=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3012,cbb9_3013⟩
def bb9_3003 : Cover := .fork 4 2 bb9_3004 bb9_3011
theorem cbb9_3003 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 0 7) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) 1 3) 13 1) bb9_3003=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3004,cbb9_3011⟩
def bb9_3001 : Cover := .fork 0 8 bb9_3002 bb9_3003
theorem cbb9_3001 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) 1 3) 13 1) bb9_3001=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3002,cbb9_3003⟩
def bb9_2999 : Cover := .fork 0 6 bb9_3000 bb9_3001
theorem cbb9_2999 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) 1 3) 13 1) bb9_2999=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3000,cbb9_3001⟩
def bb9_3023 : Cover := .fork 0 8 bb9_3024 bb9_3025
theorem cbb9_3023 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 13 2) 0 6) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 2 3) 1 3) 15 1) bb9_3023=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3024,cbb9_3025⟩

end
end KiwiLean.S0047.BaseCert
