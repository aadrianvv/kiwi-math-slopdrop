import KiwiLean.S0047.BaseGeo9Join012
import KiwiLean.S0047.BaseGeo9Join021
import KiwiLean.S0047.BaseGeo9Join026
import KiwiLean.S0047.BaseGeo9Join028
import KiwiLean.S0047.BaseGeo9Join030
import KiwiLean.S0047.BaseGeo9Part039
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_5497 : Cover := .fork 3 3 bb9_5498 bb9_5509
theorem cbb9_5497 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 3 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 0 13) bb9_5497=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5498,cbb9_5509⟩
def bb9_5496 : Cover := .fork 0 13 bb9_5497 bb9_5516
theorem cbb9_5496 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 3 3) (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) bb9_5496=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5497,cbb9_5516⟩
def bb9_5464 : Cover := .fork 3 2 bb9_5465 bb9_5496
theorem cbb9_5464 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) bb9_5464=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5465,cbb9_5496⟩
def bb9_5529 : Cover := .fork 2 2 bb9_5530 bb9_5535
theorem cbb9_5529 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 0 15) 1 11) (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 2 3) 0 16) bb9_5529=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5530,cbb9_5535⟩
def bb9_5523 : Cover := .fork 1 10 bb9_5524 bb9_5529
theorem cbb9_5523 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 0 15) (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 2 3) 0 16) bb9_5523=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5524,cbb9_5529⟩
def bb9_5522 : Cover := .fork 0 16 bb9_5523 bb9_5536
theorem cbb9_5522 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 0 15) (upperCut (upperCut (fun _=>tri 9) 4 2) 2 3) bb9_5522=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5523,cbb9_5536⟩
def bb9_5541 : Cover := .fork 3 2 bb9_5542 bb9_5547
theorem cbb9_5541 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 0 15) 2 4) (upperCut (fun _=>tri 9) 4 2) bb9_5541=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5542,cbb9_5547⟩
def bb9_5521 : Cover := .fork 2 3 bb9_5522 bb9_5541
theorem cbb9_5521 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 0 15) (upperCut (fun _=>tri 9) 4 2) bb9_5521=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5522,cbb9_5541⟩
def bb9_5463 : Cover := .fork 0 14 bb9_5464 bb9_5521
theorem cbb9_5463 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) (upperCut (fun _=>tri 9) 4 2) bb9_5463=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5464,cbb9_5521⟩
def bb9_5391 : Cover := .fork 1 8 bb9_5392 bb9_5463
theorem cbb9_5391 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) (upperCut (fun _=>tri 9) 4 2) bb9_5391=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5392,cbb9_5463⟩
def bb9_5554 : Cover := .fork 0 13 bb9_5555 bb9_5558
theorem cbb9_5554 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 6 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 10 0) 7 2) 0 14) bb9_5554=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5555,cbb9_5558⟩
def bb9_5553 : Cover := .fork 0 14 bb9_5554 bb9_5561
theorem cbb9_5553 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 6 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 10 0) 7 2) bb9_5553=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5554,cbb9_5561⟩
def bb9_5563 : Cover := .fork 0 14 bb9_5564 bb9_5569
theorem cbb9_5563 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 6 3) 7 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 10 0) 9 0) bb9_5563=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5564,cbb9_5569⟩
def bb9_5562 : Cover := .fork 9 0 bb9_5563 bb9_5570
theorem cbb9_5562 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 6 3) 7 3) (upperCut (upperCut (fun _=>tri 9) 2 4) 10 0) bb9_5562=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5563,cbb9_5570⟩
def bb9_5552 : Cover := .fork 7 2 bb9_5553 bb9_5562
theorem cbb9_5552 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 6 3) (upperCut (upperCut (fun _=>tri 9) 2 4) 10 0) bb9_5552=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5553,cbb9_5562⟩
def bb9_5550 : Cover := .fork 6 2 bb9_5551 bb9_5552
theorem cbb9_5550 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) (upperCut (upperCut (fun _=>tri 9) 2 4) 10 0) bb9_5550=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5551,cbb9_5552⟩
def bb9_5573 : Cover := .fork 0 14 bb9_5574 bb9_5579
theorem cbb9_5573 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 9 1) 2 3) bb9_5573=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5574,cbb9_5579⟩
def bb9_5582 : Cover := .fork 0 14 bb9_5583 bb9_5588
theorem cbb9_5582 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) 2 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 9 1) 3 3) 5 2) bb9_5582=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5583,cbb9_5588⟩
def bb9_5581 : Cover := .fork 5 2 bb9_5582 bb9_5589
theorem cbb9_5581 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) 2 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 9 1) 3 3) bb9_5581=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5582,cbb9_5589⟩
def bb9_5580 : Cover := .fork 3 3 bb9_5581 bb9_5590
theorem cbb9_5580 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) 2 4) (upperCut (upperCut (fun _=>tri 9) 2 4) 9 1) bb9_5580=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5581,cbb9_5590⟩
def bb9_5572 : Cover := .fork 2 3 bb9_5573 bb9_5580
theorem cbb9_5572 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) (upperCut (upperCut (fun _=>tri 9) 2 4) 9 1) bb9_5572=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5573,cbb9_5580⟩
def bb9_5594 : Cover := .fork 1 8 bb9_5595 bb9_5600
theorem cbb9_5594 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) 9 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 2 3) 10 1) 0 13) bb9_5594=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5595,cbb9_5600⟩
def bb9_5593 : Cover := .fork 0 13 bb9_5594 bb9_5601
theorem cbb9_5593 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) 9 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 2 3) 10 1) bb9_5593=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5594,cbb9_5601⟩
def bb9_5592 : Cover := .fork 10 1 bb9_5593 bb9_5602
theorem cbb9_5592 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) 9 2) (upperCut (upperCut (fun _=>tri 9) 2 4) 2 3) bb9_5592=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5593,cbb9_5602⟩
def bb9_5591 : Cover := .fork 2 3 bb9_5592 bb9_5603
theorem cbb9_5591 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) 9 2) (upperCut (fun _=>tri 9) 2 4) bb9_5591=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5592,cbb9_5603⟩
def bb9_5571 : Cover := .fork 9 1 bb9_5572 bb9_5591
theorem cbb9_5571 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) (upperCut (fun _=>tri 9) 2 4) bb9_5571=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5572,cbb9_5591⟩
def bb9_5549 : Cover := .fork 10 0 bb9_5550 bb9_5571
theorem cbb9_5549 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) (upperCut (fun _=>tri 9) 2 4) bb9_5549=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5550,cbb9_5571⟩
def bb9_5609 : Cover := .fork 5 2 bb9_5610 bb9_5615
theorem cbb9_5609 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 2 5) 2 6) (upperCut (fun _=>tri 9) 0 13) bb9_5609=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5610,cbb9_5615⟩
def bb9_5605 : Cover := .fork 2 5 bb9_5606 bb9_5609
theorem cbb9_5605 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 2 5) (upperCut (fun _=>tri 9) 0 13) bb9_5605=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5606,cbb9_5609⟩
def bb9_5617 : Cover := .fork 0 14 bb9_5618 bb9_5623
theorem cbb9_5617 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 2 5) 0 14) (upperCut (fun _=>tri 9) 1 7) bb9_5617=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5618,cbb9_5623⟩
def bb9_5616 : Cover := .fork 1 7 bb9_5617 bb9_5624
theorem cbb9_5616 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 2 5) 0 14) (fun _=>tri 9) bb9_5616=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5617,cbb9_5624⟩
def bb9_5604 : Cover := .fork 0 13 bb9_5605 bb9_5616
theorem cbb9_5604 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 2 5) (fun _=>tri 9) bb9_5604=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5605,cbb9_5616⟩
def bb9_5548 : Cover := .fork 2 4 bb9_5549 bb9_5604
theorem cbb9_5548 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) (fun _=>tri 9) bb9_5548=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5549,cbb9_5604⟩
def bb9_5390 : Cover := .fork 4 2 bb9_5391 bb9_5548
theorem cbb9_5390 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) (fun _=>tri 9) bb9_5390=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5391,cbb9_5548⟩
def bb9_5026 : Cover := .fork 0 12 bb9_5027 bb9_5390
theorem cbb9_5026 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) (fun _=>tri 9) bb9_5026=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5027,cbb9_5390⟩
def bb9_4720 : Cover := .fork 8 1 bb9_4721 bb9_5026
theorem cbb9_4720 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) (fun _=>tri 9) bb9_4720=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4721,cbb9_5026⟩
def bb9_3846 : Cover := .fork 0 10 bb9_3847 bb9_4720
theorem cbb9_3846 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 1 7) (fun _=>tri 9) bb9_3846=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3847,cbb9_4720⟩
def bb9_2316 : Cover := .fork 1 6 bb9_2317 bb9_3846
theorem cbb9_2316 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 7 2) (fun _=>tri 9) bb9_2316=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2317,cbb9_3846⟩
def bb9_0000 : Cover := .fork 7 1 bb9_0001 bb9_2316
theorem cbb9_0000 : checkTree 9 (fun _=>true) (fun _=>true) startLo (fun _=>tri 9) bb9_0000=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0001,cbb9_2316⟩

end
end KiwiLean.S0047.BaseCert
