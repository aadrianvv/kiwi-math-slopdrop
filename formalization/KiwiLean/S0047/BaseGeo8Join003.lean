import KiwiLean.S0047.BaseGeo8Join002
import KiwiLean.S0047.BaseGeo8Part003
import KiwiLean.S0047.BaseGeo8Part004
import KiwiLean.S0047.BaseGeo8Part005
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_0566 : Cover := .fork 4 2 bb8_0567 bb8_0572
theorem cbb8_0566 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 13 1) 15 1) 3 4) (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) bb8_0566=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0567,cbb8_0572⟩
def bb8_0552 : Cover := .fork 3 3 bb8_0553 bb8_0566
theorem cbb8_0552 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 13 1) 15 1) (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) bb8_0552=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0553,cbb8_0566⟩
def bb8_0538 : Cover := .fork 15 0 bb8_0539 bb8_0552
theorem cbb8_0538 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 13 1) (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) bb8_0538=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0539,cbb8_0552⟩
def bb8_0502 : Cover := .fork 13 0 bb8_0503 bb8_0538
theorem cbb8_0502 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) bb8_0502=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0503,cbb8_0538⟩
def bb8_0412 : Cover := .fork 2 4 bb8_0413 bb8_0502
theorem cbb8_0412 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 1 5) (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) bb8_0412=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0413,cbb8_0502⟩
def bb8_0378 : Cover := .fork 1 4 bb8_0379 bb8_0412
theorem cbb8_0378 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 10 1) (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) bb8_0378=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0379,cbb8_0412⟩
def bb8_0588 : Cover := .fork 21 0 bb8_0589 bb8_0590
theorem cbb8_0588 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 15 1) 18 1) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 7 1) 4 1) bb8_0588=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0589,cbb8_0590⟩
def bb8_0587 : Cover := .fork 4 1 bb8_0588 bb8_0595
theorem cbb8_0587 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 15 1) 18 1) 1 5) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 7 1) bb8_0587=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0588,cbb8_0595⟩
def bb8_0585 : Cover := .fork 1 4 bb8_0586 bb8_0587
theorem cbb8_0585 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 15 1) 18 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 7 1) bb8_0585=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0586,cbb8_0587⟩
def bb8_0583 : Cover := .fork 18 0 bb8_0584 bb8_0585
theorem cbb8_0583 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 15 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 7 1) bb8_0583=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0584,cbb8_0585⟩
def bb8_0577 : Cover := .fork 15 0 bb8_0578 bb8_0583
theorem cbb8_0577 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 0 7) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 7 1) bb8_0577=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0578,cbb8_0583⟩
def bb8_0609 : Cover := .fork 4 3 bb8_0610 bb8_0615
theorem cbb8_0609 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 1 5) 8 1) bb8_0609=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0610,cbb8_0615⟩
def bb8_0603 : Cover := .fork 3 3 bb8_0604 bb8_0609
theorem cbb8_0603 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 1 5) 8 1) bb8_0603=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0604,cbb8_0609⟩
def bb8_0620 : Cover := .fork 3 3 bb8_0621 bb8_0624
theorem cbb8_0620 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 8 2) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 1 5) bb8_0620=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0621,cbb8_0624⟩
def bb8_0618 : Cover := .fork 1 4 bb8_0619 bb8_0620
theorem cbb8_0618 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 8 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 1 5) bb8_0618=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0619,cbb8_0620⟩
def bb8_0602 : Cover := .fork 8 1 bb8_0603 bb8_0618
theorem cbb8_0602 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 1 5) bb8_0602=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0603,cbb8_0618⟩
def bb8_0632 : Cover := .fork 8 1 bb8_0633 bb8_0636
theorem cbb8_0632 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 2 4) 5 2) 1 6) bb8_0632=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0633,cbb8_0636⟩
def bb8_0639 : Cover := .fork 8 1 bb8_0640 bb8_0643
theorem cbb8_0639 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 1 6) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 2 4) 5 2) bb8_0639=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0640,cbb8_0643⟩
def bb8_0631 : Cover := .fork 1 6 bb8_0632 bb8_0639
theorem cbb8_0631 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 2 4) 5 2) bb8_0631=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0632,cbb8_0639⟩
def bb8_0630 : Cover := .fork 5 2 bb8_0631 bb8_0646
theorem cbb8_0630 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 1 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 2 4) bb8_0630=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0631,cbb8_0646⟩
def bb8_0650 : Cover := .fork 1 6 bb8_0651 bb8_0656
theorem cbb8_0650 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 1 6) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 3 3) bb8_0650=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0651,cbb8_0656⟩
def bb8_0649 : Cover := .fork 3 3 bb8_0650 bb8_0657
theorem cbb8_0649 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 1 6) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) bb8_0649=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0650,cbb8_0657⟩
def bb8_0629 : Cover := .fork 2 4 bb8_0630 bb8_0649
theorem cbb8_0629 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 1 6) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) bb8_0629=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0630,cbb8_0649⟩
def bb8_0601 : Cover := .fork 1 5 bb8_0602 bb8_0629
theorem cbb8_0601 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) bb8_0601=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0602,cbb8_0629⟩
def bb8_0660 : Cover := .fork 5 2 bb8_0661 bb8_0662
theorem cbb8_0660 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 9 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 2 3) 14 0) bb8_0660=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0661,cbb8_0662⟩
def bb8_0667 : Cover := .fork 1 3 bb8_0668 bb8_0669
theorem cbb8_0667 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 9 2) 14 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 2 3) bb8_0667=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0668,cbb8_0669⟩
def bb8_0659 : Cover := .fork 14 0 bb8_0660 bb8_0667
theorem cbb8_0659 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 9 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 2 3) bb8_0659=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0660,cbb8_0667⟩
def bb8_0675 : Cover := .fork 2 4 bb8_0676 bb8_0681
theorem cbb8_0675 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 9 2) 2 4) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 4 2) bb8_0675=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0676,cbb8_0681⟩
def bb8_0674 : Cover := .fork 4 2 bb8_0675 bb8_0682
theorem cbb8_0674 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 9 2) 2 4) (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) bb8_0674=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0675,cbb8_0682⟩
def bb8_0658 : Cover := .fork 2 3 bb8_0659 bb8_0674
theorem cbb8_0658 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 9 2) (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) bb8_0658=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0659,cbb8_0674⟩
def bb8_0600 : Cover := .fork 9 1 bb8_0601 bb8_0658
theorem cbb8_0600 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) bb8_0600=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0601,cbb8_0658⟩
def bb8_0576 : Cover := .fork 7 1 bb8_0577 bb8_0600
theorem cbb8_0576 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 0 7) (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) bb8_0576=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0577,cbb8_0600⟩
def bb8_0692 : Cover := .fork 12 0 bb8_0693 bb8_0694
theorem cbb8_0692 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) 1 5) 6 2) bb8_0692=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0693,cbb8_0694⟩
def bb8_0704 : Cover := .fork 8 2 bb8_0705 bb8_0706
theorem cbb8_0704 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 6 3) 9 2) 7 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) 1 5) 1 3) bb8_0704=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0705,cbb8_0706⟩
def bb8_0711 : Cover := .fork 1 4 bb8_0712 bb8_0717
theorem cbb8_0711 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 6 3) 9 2) 7 3) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) 1 5) bb8_0711=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0712,cbb8_0717⟩
def bb8_0703 : Cover := .fork 1 3 bb8_0704 bb8_0711
theorem cbb8_0703 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 6 3) 9 2) 7 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) 1 5) bb8_0703=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0704,cbb8_0711⟩
def bb8_0701 : Cover := .fork 7 2 bb8_0702 bb8_0703
theorem cbb8_0701 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 6 3) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) 1 5) bb8_0701=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0702,cbb8_0703⟩
def bb8_0699 : Cover := .fork 9 1 bb8_0700 bb8_0701
theorem cbb8_0699 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) 1 5) bb8_0699=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0700,cbb8_0701⟩
def bb8_0691 : Cover := .fork 6 2 bb8_0692 bb8_0699
theorem cbb8_0691 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) 1 5) bb8_0691=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0692,cbb8_0699⟩
def bb8_0719 : Cover := .fork 2 3 bb8_0720 bb8_0723
theorem cbb8_0719 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) 2 4) bb8_0719=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0720,cbb8_0723⟩
def bb8_0718 : Cover := .fork 2 4 bb8_0719 bb8_0726
theorem cbb8_0718 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 1 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) bb8_0718=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0719,cbb8_0726⟩
def bb8_0690 : Cover := .fork 1 5 bb8_0691 bb8_0718
theorem cbb8_0690 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) bb8_0690=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0691,cbb8_0718⟩
def bb8_0732 : Cover := .fork 8 1 bb8_0733 bb8_0736
theorem cbb8_0732 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 1 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 7) bb8_0732=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0733,cbb8_0736⟩
def bb8_0731 : Cover := .fork 1 7 bb8_0732 bb8_0739
theorem cbb8_0731 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 1 7) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) bb8_0731=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0732,cbb8_0739⟩
def bb8_0689 : Cover := .fork 1 6 bb8_0690 bb8_0731
theorem cbb8_0689 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) bb8_0689=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0690,cbb8_0731⟩

end
end KiwiLean.S0047.BaseCert
