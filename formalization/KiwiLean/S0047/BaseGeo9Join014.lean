import KiwiLean.S0047.BaseGeo9Join013
import KiwiLean.S0047.BaseGeo9Part017
import KiwiLean.S0047.BaseGeo9Part018
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_2510 : Cover := .fork 2 5 bb9_2511 bb9_2518
theorem cbb9_2510 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 4 4) 10 2) 1 6) 3 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) bb9_2510=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2511,cbb9_2518⟩
def bb9_2508 : Cover := .fork 3 4 bb9_2509 bb9_2510
theorem cbb9_2508 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 4 4) 10 2) 1 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) bb9_2508=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2509,cbb9_2510⟩
def bb9_2504 : Cover := .fork 1 5 bb9_2505 bb9_2508
theorem cbb9_2504 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 4 4) 10 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) bb9_2504=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2505,cbb9_2508⟩
def bb9_2492 : Cover := .fork 10 1 bb9_2493 bb9_2504
theorem cbb9_2492 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 4 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) bb9_2492=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2493,cbb9_2504⟩
def bb9_2456 : Cover := .fork 4 3 bb9_2457 bb9_2492
theorem cbb9_2456 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 13 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) bb9_2456=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2457,cbb9_2492⟩
def bb9_2523 : Cover := .fork 1 5 bb9_2524 bb9_2527
theorem cbb9_2523 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 14) 3 3) 4 2) 3 2) bb9_2523=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2524,cbb9_2527⟩
def bb9_2522 : Cover := .fork 3 2 bb9_2523 bb9_2532
theorem cbb9_2522 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 14) 3 3) 4 2) bb9_2522=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2523,cbb9_2532⟩
def bb9_2535 : Cover := .fork 5 2 bb9_2536 bb9_2539
theorem cbb9_2535 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 14) 3 3) bb9_2535=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2536,cbb9_2539⟩
def bb9_2521 : Cover := .fork 4 2 bb9_2522 bb9_2535
theorem cbb9_2521 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 14) 3 3) bb9_2521=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2522,cbb9_2535⟩
def bb9_2520 : Cover := .fork 3 3 bb9_2521 bb9_2542
theorem cbb9_2520 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 14) bb9_2520=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2521,cbb9_2542⟩
def bb9_2547 : Cover := .fork 4 2 bb9_2548 bb9_2549
theorem cbb9_2547 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 9 1) 8 1) bb9_2547=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2548,cbb9_2549⟩
def bb9_2555 : Cover := .fork 0 18 bb9_2556 bb9_2557
theorem cbb9_2555 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) 0 15) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 9 1) 2 3) bb9_2555=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2556,cbb9_2557⟩
def bb9_2554 : Cover := .fork 2 3 bb9_2555 bb9_2562
theorem cbb9_2554 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) 0 15) 8 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 9 1) bb9_2554=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2555,cbb9_2562⟩
def bb9_2546 : Cover := .fork 8 1 bb9_2547 bb9_2554
theorem cbb9_2546 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) 0 15) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 9 1) bb9_2546=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2547,cbb9_2554⟩
def bb9_2545 : Cover := .fork 9 1 bb9_2546 bb9_2563
theorem cbb9_2545 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) 0 15) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) bb9_2545=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2546,cbb9_2563⟩
def bb9_2519 : Cover := .fork 0 14 bb9_2520 bb9_2545
theorem cbb9_2519 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) bb9_2519=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2520,cbb9_2545⟩
def bb9_2455 : Cover := .fork 0 11 bb9_2456 bb9_2519
theorem cbb9_2455 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 13 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) bb9_2455=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2456,cbb9_2519⟩
def bb9_2319 : Cover := .fork 13 0 bb9_2320 bb9_2455
theorem cbb9_2319 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 7 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) bb9_2319=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2320,cbb9_2455⟩
def bb9_2573 : Cover := .fork 3 4 bb9_2574 bb9_2575
theorem cbb9_2573 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 20 0) 0 10) bb9_2573=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2574,cbb9_2575⟩
def bb9_2571 : Cover := .fork 4 3 bb9_2572 bb9_2573
theorem cbb9_2571 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 16 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 20 0) 0 10) bb9_2571=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2572,cbb9_2573⟩
def bb9_2580 : Cover := .fork 0 13 bb9_2581 bb9_2584
theorem cbb9_2580 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 0 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 20 0) bb9_2580=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2581,cbb9_2584⟩
def bb9_2570 : Cover := .fork 0 10 bb9_2571 bb9_2580
theorem cbb9_2570 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 16 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 20 0) bb9_2570=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2571,cbb9_2580⟩
def bb9_2602 : Cover := .fork 1 3 bb9_2603 bb9_2608
theorem cbb9_2602 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 0 9) 0 11) 8 2) 21 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 23 0) bb9_2602=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2603,cbb9_2608⟩
def bb9_2598 : Cover := .fork 21 0 bb9_2599 bb9_2602
theorem cbb9_2598 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 0 9) 0 11) 8 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 23 0) bb9_2598=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2599,cbb9_2602⟩
def bb9_2594 : Cover := .fork 8 1 bb9_2595 bb9_2598
theorem cbb9_2594 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 0 9) 0 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 23 0) bb9_2594=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2595,cbb9_2598⟩
def bb9_2592 : Cover := .fork 0 10 bb9_2593 bb9_2594
theorem cbb9_2592 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 0 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 23 0) bb9_2592=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2593,cbb9_2594⟩
def bb9_2588 : Cover := .fork 0 8 bb9_2589 bb9_2592
theorem cbb9_2588 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 23 0) bb9_2588=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2589,cbb9_2592⟩
def bb9_2616 : Cover := .fork 0 8 bb9_2617 bb9_2618
theorem cbb9_2616 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 23 1) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 8 1) 3 2) 2 2) 1 3) 0 10) bb9_2616=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2617,cbb9_2618⟩
def bb9_2615 : Cover := .fork 0 10 bb9_2616 bb9_2623
theorem cbb9_2615 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 23 1) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 8 1) 3 2) 2 2) 1 3) bb9_2615=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2616,cbb9_2623⟩
def bb9_2624 : Cover := .fork 0 9 bb9_2625 bb9_2630
theorem cbb9_2624 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 23 1) 0 7) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 8 1) 3 2) 2 2) bb9_2624=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2625,cbb9_2630⟩
def bb9_2614 : Cover := .fork 1 3 bb9_2615 bb9_2624
theorem cbb9_2614 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 23 1) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 8 1) 3 2) 2 2) bb9_2614=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2615,cbb9_2624⟩
def bb9_2613 : Cover := .fork 2 2 bb9_2614 bb9_2631
theorem cbb9_2613 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 23 1) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 8 1) 3 2) bb9_2613=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2614,cbb9_2631⟩
def bb9_2634 : Cover := .fork 4 2 bb9_2635 bb9_2640
theorem cbb9_2634 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 23 1) 0 7) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 8 1) bb9_2634=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2635,cbb9_2640⟩
def bb9_2612 : Cover := .fork 3 2 bb9_2613 bb9_2634
theorem cbb9_2612 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 23 1) 0 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 8 1) bb9_2612=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2613,cbb9_2634⟩
def bb9_2650 : Cover := .fork 9 1 bb9_2651 bb9_2656
theorem cbb9_2650 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 23 1) 0 7) 8 2) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 2 2) 0 10) 0 9) bb9_2650=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2651,cbb9_2656⟩
def bb9_2649 : Cover := .fork 0 9 bb9_2650 bb9_2661
theorem cbb9_2649 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 23 1) 0 7) 8 2) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 2 2) 0 10) bb9_2649=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2650,cbb9_2661⟩
def bb9_2666 : Cover := .fork 0 11 bb9_2667 bb9_2672
theorem cbb9_2666 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 23 1) 0 7) 8 2) 0 9) 0 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 2 2) bb9_2666=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2667,cbb9_2672⟩
def bb9_2648 : Cover := .fork 0 10 bb9_2649 bb9_2666
theorem cbb9_2648 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 23 1) 0 7) 8 2) 0 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 2 2) bb9_2648=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2649,cbb9_2666⟩
def bb9_2675 : Cover := .fork 4 2 bb9_2676 bb9_2681
theorem cbb9_2675 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 23 1) 0 7) 8 2) 0 9) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 1 3) 0 9) bb9_2675=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2676,cbb9_2681⟩
def bb9_2674 : Cover := .fork 0 9 bb9_2675 bb9_2684
theorem cbb9_2674 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 23 1) 0 7) 8 2) 0 9) 2 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) 1 3) bb9_2674=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2675,cbb9_2684⟩
def bb9_2689 : Cover := .fork 0 9 bb9_2690 bb9_2695
theorem cbb9_2689 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 23 1) 0 7) 8 2) 0 9) 2 3) 1 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) bb9_2689=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2690,cbb9_2695⟩
def bb9_2673 : Cover := .fork 1 3 bb9_2674 bb9_2689
theorem cbb9_2673 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 23 1) 0 7) 8 2) 0 9) 2 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) bb9_2673=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2674,cbb9_2689⟩
def bb9_2647 : Cover := .fork 2 2 bb9_2648 bb9_2673
theorem cbb9_2647 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 23 1) 0 7) 8 2) 0 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) bb9_2647=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2648,cbb9_2673⟩
def bb9_2645 : Cover := .fork 0 8 bb9_2646 bb9_2647
theorem cbb9_2645 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 23 1) 0 7) 8 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) bb9_2645=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2646,cbb9_2647⟩
def bb9_2611 : Cover := .fork 8 1 bb9_2612 bb9_2645
theorem cbb9_2611 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 20 1) 23 1) 0 7) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 10 1) bb9_2611=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2612,cbb9_2645⟩

end
end KiwiLean.S0047.BaseCert
