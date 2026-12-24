import KiwiLean.S0047.BaseGeo9Join014
import KiwiLean.S0047.BaseGeo9Part018
import KiwiLean.S0047.BaseGeo9Part019
import KiwiLean.S0047.BaseGeo9Part020
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_2609 : Cover := .fork 0 6 bb9_2610 bb9_2611
theorem cbb9_2609 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 23 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) bb9_2609=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2610,cbb9_2611⟩
def bb9_2587 : Cover := .fork 23 0 bb9_2588 bb9_2609
theorem cbb9_2587 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) bb9_2587=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2588,cbb9_2609⟩
def bb9_2569 : Cover := .fork 20 0 bb9_2570 bb9_2587
theorem cbb9_2569 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 16 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) bb9_2569=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2570,cbb9_2587⟩
def bb9_2706 : Cover := .fork 1 3 bb9_2707 bb9_2710
theorem cbb9_2706 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 0 10) 0 9) 2 3) 2 2) 1 4) bb9_2706=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2707,cbb9_2710⟩
def bb9_2705 : Cover := .fork 1 4 bb9_2706 bb9_2713
theorem cbb9_2705 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 0 10) 0 9) 2 3) 2 2) bb9_2705=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2706,cbb9_2713⟩
def bb9_2714 : Cover := .fork 1 4 bb9_2715 bb9_2720
theorem cbb9_2714 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 9) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 0 10) 0 9) 2 3) bb9_2714=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2715,cbb9_2720⟩
def bb9_2704 : Cover := .fork 2 2 bb9_2705 bb9_2714
theorem cbb9_2704 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 0 10) 0 9) 2 3) bb9_2704=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2705,cbb9_2714⟩
def bb9_2703 : Cover := .fork 2 3 bb9_2704 bb9_2721
theorem cbb9_2703 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 0 10) 0 9) bb9_2703=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2704,cbb9_2721⟩
def bb9_2726 : Cover := .fork 2 2 bb9_2727 bb9_2732
theorem cbb9_2726 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 9) 0 10) 14 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 0 10) bb9_2726=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2727,cbb9_2732⟩
def bb9_2724 : Cover := .fork 14 1 bb9_2725 bb9_2726
theorem cbb9_2724 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 0 10) bb9_2724=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2725,cbb9_2726⟩
def bb9_2702 : Cover := .fork 0 9 bb9_2703 bb9_2724
theorem cbb9_2702 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 0 10) bb9_2702=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2703,cbb9_2724⟩
def bb9_2700 : Cover := .fork 0 8 bb9_2701 bb9_2702
theorem cbb9_2700 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 0 10) bb9_2700=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2701,cbb9_2702⟩
def bb9_2738 : Cover := .fork 16 1 bb9_2739 bb9_2740
theorem cbb9_2738 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 11) 15 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 2 2) 0 13) 1 4) bb9_2738=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2739,cbb9_2740⟩
def bb9_2736 : Cover := .fork 15 1 bb9_2737 bb9_2738
theorem cbb9_2736 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 2 2) 0 13) 1 4) bb9_2736=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2737,cbb9_2738⟩
def bb9_2735 : Cover := .fork 1 4 bb9_2736 bb9_2745
theorem cbb9_2735 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 2 2) 0 13) bb9_2735=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2736,cbb9_2745⟩
def bb9_2748 : Cover := .fork 17 0 bb9_2749 bb9_2754
theorem cbb9_2748 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 11) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 2 2) bb9_2748=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2749,cbb9_2754⟩
def bb9_2734 : Cover := .fork 0 13 bb9_2735 bb9_2748
theorem cbb9_2734 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 2 2) bb9_2734=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2735,cbb9_2748⟩
def bb9_2755 : Cover := .fork 1 4 bb9_2756 bb9_2761
theorem cbb9_2755 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 11) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) bb9_2755=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2756,cbb9_2761⟩
def bb9_2733 : Cover := .fork 2 2 bb9_2734 bb9_2755
theorem cbb9_2733 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) bb9_2733=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2734,cbb9_2755⟩
def bb9_2699 : Cover := .fork 0 10 bb9_2700 bb9_2733
theorem cbb9_2699 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) bb9_2699=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2700,cbb9_2733⟩
def bb9_2770 : Cover := .fork 0 7 bb9_2771 bb9_2772
theorem cbb9_2770 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 3 3) 13 2) 15 2) 0 7) 17 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) bb9_2770=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2771,cbb9_2772⟩
def bb9_2768 : Cover := .fork 17 0 bb9_2769 bb9_2770
theorem cbb9_2768 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 3 3) 13 2) 15 2) 0 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) bb9_2768=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2769,cbb9_2770⟩
def bb9_2766 : Cover := .fork 0 6 bb9_2767 bb9_2768
theorem cbb9_2766 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 3 3) 13 2) 15 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) bb9_2766=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2767,cbb9_2768⟩
def bb9_2764 : Cover := .fork 15 1 bb9_2765 bb9_2766
theorem cbb9_2764 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 3 3) 13 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) bb9_2764=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2765,cbb9_2766⟩
def bb9_2762 : Cover := .fork 13 1 bb9_2763 bb9_2764
theorem cbb9_2762 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) bb9_2762=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2763,cbb9_2764⟩
def bb9_2698 : Cover := .fork 3 2 bb9_2699 bb9_2762
theorem cbb9_2698 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) bb9_2698=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2699,cbb9_2762⟩
def bb9_2787 : Cover := .fork 5 2 bb9_2788 bb9_2791
theorem cbb9_2787 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 13 2) 0 8) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 3 3) 1 4) 1 3) 0 9) bb9_2787=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2788,cbb9_2791⟩
def bb9_2785 : Cover := .fork 0 8 bb9_2786 bb9_2787
theorem cbb9_2785 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 13 2) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 3 3) 1 4) 1 3) 0 9) bb9_2785=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2786,cbb9_2787⟩
def bb9_2784 : Cover := .fork 0 9 bb9_2785 bb9_2794
theorem cbb9_2784 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 13 2) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 3 3) 1 4) 1 3) bb9_2784=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2785,cbb9_2794⟩
def bb9_2783 : Cover := .fork 1 3 bb9_2784 bb9_2799
theorem cbb9_2783 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 13 2) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 3 3) 1 4) bb9_2783=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2784,cbb9_2799⟩
def bb9_2781 : Cover := .fork 0 7 bb9_2782 bb9_2783
theorem cbb9_2781 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 13 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 3 3) 1 4) bb9_2781=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2782,cbb9_2783⟩
def bb9_2804 : Cover := .fork 0 6 bb9_2805 bb9_2806
theorem cbb9_2804 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 13 2) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 3 3) bb9_2804=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2805,cbb9_2806⟩
def bb9_2780 : Cover := .fork 1 4 bb9_2781 bb9_2804
theorem cbb9_2780 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 13 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 3 3) bb9_2780=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2781,cbb9_2804⟩
def bb9_2778 : Cover := .fork 13 1 bb9_2779 bb9_2780
theorem cbb9_2778 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 3 3) bb9_2778=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2779,cbb9_2780⟩
def bb9_2816 : Cover := .fork 1 4 bb9_2817 bb9_2822
theorem cbb9_2816 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 3 4) 12 2) 17 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 3) bb9_2816=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2817,cbb9_2822⟩
def bb9_2814 : Cover := .fork 17 0 bb9_2815 bb9_2816
theorem cbb9_2814 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 3 4) 12 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 3) bb9_2814=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2815,cbb9_2816⟩
def bb9_2812 : Cover := .fork 12 1 bb9_2813 bb9_2814
theorem cbb9_2812 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 3) bb9_2812=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2813,cbb9_2814⟩
def bb9_2829 : Cover := .fork 17 0 bb9_2830 bb9_2833
theorem cbb9_2829 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 3 4) 4 4) 5 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) bb9_2829=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2830,cbb9_2833⟩
def bb9_2823 : Cover := .fork 5 2 bb9_2824 bb9_2829
theorem cbb9_2823 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 3 4) 4 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) bb9_2823=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2824,cbb9_2829⟩
def bb9_2811 : Cover := .fork 4 3 bb9_2812 bb9_2823
theorem cbb9_2811 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 3 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) bb9_2811=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2812,cbb9_2823⟩
def bb9_2777 : Cover := .fork 3 3 bb9_2778 bb9_2811
theorem cbb9_2777 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) bb9_2777=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2778,cbb9_2811⟩
def bb9_2697 : Cover := .fork 4 2 bb9_2698 bb9_2777
theorem cbb9_2697 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) bb9_2697=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2698,cbb9_2777⟩
def bb9_2848 : Cover := .fork 11 1 bb9_2849 bb9_2852
theorem cbb9_2848 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 23 1) 0 7) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 13 1) 1 3) 1 2) bb9_2848=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2849,cbb9_2852⟩
def bb9_2858 : Cover := .fork 2 2 bb9_2859 bb9_2864
theorem cbb9_2858 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 23 1) 0 7) 0 9) 1 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 13 1) 1 3) 0 9) bb9_2858=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2859,cbb9_2864⟩
def bb9_2857 : Cover := .fork 0 9 bb9_2858 bb9_2867
theorem cbb9_2857 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 23 1) 0 7) 0 9) 1 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 3 2) 13 1) 1 3) bb9_2857=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2858,cbb9_2867⟩

end
end KiwiLean.S0047.BaseCert
