import KiwiLean.R400.GoldbergFourierPhaseTape

/- Kernel-replayed numeric witness. The source of the literal data is untrusted. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000

namespace KiwiLean.R400.Generated.PhaseP8

open IntervalReplay FourierCheck NumericTape FourierSigns

private def coreBox0 : Rectangle := ⟨⟨999999999999999999999999999999999873, 1000000000000000000000000000000000190⟩,
    ⟨-190, 190⟩⟩
private theorem corePhase0 : phaseBox (8) (0) = .ok coreBox0 := by decide +kernel

private def coreBox1 : Rectangle := ⟨⟨-500000000000000000000000000000000771, -499999999999999999999999999999999195⟩,
    ⟨-866025403784438646763723170752936974, -866025403784438646763723170752935422⟩⟩
private theorem corePhase1 : phaseBox (8) (1) = .ok coreBox1 := by decide +kernel

private def coreBox2 : Rectangle := ⟨⟨-500000000000000000000000000000001446, -499999999999999999999999999999998609⟩,
    ⟨866025403784438646763723170752934768, 866025403784438646763723170752937628⟩⟩
private theorem corePhase2 : phaseBox (8) (2) = .ok coreBox2 := by decide +kernel

private def coreBox3 : Rectangle := ⟨⟨999999999999999999999999999999998837, 1000000000000000000000000000000001166⟩,
    ⟨-1142, 1190⟩⟩
private theorem corePhase3 : phaseBox (8) (3) = .ok coreBox3 := by decide +kernel

private def coreBox4 : Rectangle := ⟨⟨-500000000000000000000000000000003073, -499999999999999999999999999999996904⟩,
    ⟨-866025403784438646763723170752939268, -866025403784438646763723170752933118⟩⟩
private theorem corePhase4 : phaseBox (8) (4) = .ok coreBox4 := by decide +kernel

private def coreBox5 : Rectangle := ⟨⟨-500000000000000000000000000000003605, -499999999999999999999999999999996363⟩,
    ⟨866025403784438646763723170752932538, 866025403784438646763723170752939796⟩⟩
private theorem corePhase5 : phaseBox (8) (5) = .ok coreBox5 := by decide +kernel

private def coreBox6 : Rectangle := ⟨⟨999999999999999999999999999999998025, 1000000000000000000000000000000001934⟩,
    ⟨-1966, 1950⟩⟩
private theorem corePhase6 : phaseBox (8) (6) = .ok coreBox6 := by decide +kernel

private def coreBox7 : Rectangle := ⟨⟨-500000000000000000000000000000005501, -499999999999999999999999999999994523⟩,
    ⟨-866025403784438646763723170752941638, -866025403784438646763723170752930674⟩⟩
private theorem corePhase7 : phaseBox (8) (7) = .ok coreBox7 := by decide +kernel

private def coreBox8 : Rectangle := ⟨⟨-500000000000000000000000000000007068, -499999999999999999999999999999992881⟩,
    ⟨866025403784438646763723170752929070, 866025403784438646763723170752943268⟩⟩
private theorem corePhase8 : phaseBox (8) (8) = .ok coreBox8 := by decide +kernel

private def coreBox9 : Rectangle := ⟨⟨999999999999999999999999999999995621, 1000000000000000000000000000000004422⟩,
    ⟨-4418, 4394⟩⟩
private theorem corePhase9 : phaseBox (8) (9) = .ok coreBox9 := by decide +kernel

private def coreBox10 : Rectangle := ⟨⟨-500000000000000000000000000000008621, -499999999999999999999999999999991402⟩,
    ⟨-866025403784438646763723170752944760, -866025403784438646763723170752927554⟩⟩
private theorem corePhase10 : phaseBox (8) (10) = .ok coreBox10 := by decide +kernel

private def coreBox11 : Rectangle := ⟨⟨-500000000000000000000000000000008142, -499999999999999999999999999999991827⟩,
    ⟨866025403784438646763723170752928056, 866025403784438646763723170752944384⟩⟩
private theorem corePhase11 : phaseBox (8) (11) = .ok coreBox11 := by decide +kernel

private def coreBox12 : Rectangle := ⟨⟨999999999999999999999999999999996433, 1000000000000000000000000000000003486⟩,
    ⟨-3598, 3470⟩⟩
private theorem corePhase12 : phaseBox (8) (12) = .ok coreBox12 := by decide +kernel

private def cellBox0 : Rectangle := mirror coreBox12
private theorem step0 : phaseBox (8) (signedSample 0) = .ok cellBox0 :=
  (phaseBox_neg_index (8) (12)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase12)

private def cellBox1 : Rectangle := mirror coreBox11
private theorem step1 : phaseBox (8) (signedSample 1) = .ok cellBox1 :=
  (phaseBox_neg_index (8) (11)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase11)

private def cellBox2 : Rectangle := mirror coreBox10
private theorem step2 : phaseBox (8) (signedSample 2) = .ok cellBox2 :=
  (phaseBox_neg_index (8) (10)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase10)

private def cellBox3 : Rectangle := mirror coreBox9
private theorem step3 : phaseBox (8) (signedSample 3) = .ok cellBox3 :=
  (phaseBox_neg_index (8) (9)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase9)

private def cellBox4 : Rectangle := mirror coreBox8
private theorem step4 : phaseBox (8) (signedSample 4) = .ok cellBox4 :=
  (phaseBox_neg_index (8) (8)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase8)

private def cellBox5 : Rectangle := mirror coreBox7
private theorem step5 : phaseBox (8) (signedSample 5) = .ok cellBox5 :=
  (phaseBox_neg_index (8) (7)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase7)

private def cellBox6 : Rectangle := mirror coreBox6
private theorem step6 : phaseBox (8) (signedSample 6) = .ok cellBox6 :=
  (phaseBox_neg_index (8) (6)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase6)

private def cellBox7 : Rectangle := mirror coreBox5
private theorem step7 : phaseBox (8) (signedSample 7) = .ok cellBox7 :=
  (phaseBox_neg_index (8) (5)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase5)

private def cellBox8 : Rectangle := mirror coreBox4
private theorem step8 : phaseBox (8) (signedSample 8) = .ok cellBox8 :=
  (phaseBox_neg_index (8) (4)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase4)

private def cellBox9 : Rectangle := mirror coreBox3
private theorem step9 : phaseBox (8) (signedSample 9) = .ok cellBox9 :=
  (phaseBox_neg_index (8) (3)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase3)

private def cellBox10 : Rectangle := mirror coreBox2
private theorem step10 : phaseBox (8) (signedSample 10) = .ok cellBox10 :=
  (phaseBox_neg_index (8) (2)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase2)

private def cellBox11 : Rectangle := mirror coreBox1
private theorem step11 : phaseBox (8) (signedSample 11) = .ok cellBox11 :=
  (phaseBox_neg_index (8) (1)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase1)

private def cellBox12 : Rectangle := coreBox0
private theorem step12 : phaseBox (8) (signedSample 12) = .ok cellBox12 :=
  corePhase0

private def cellBox13 : Rectangle := coreBox1
private theorem step13 : phaseBox (8) (signedSample 13) = .ok cellBox13 :=
  corePhase1

private def cellBox14 : Rectangle := coreBox2
private theorem step14 : phaseBox (8) (signedSample 14) = .ok cellBox14 :=
  corePhase2

private def cellBox15 : Rectangle := coreBox3
private theorem step15 : phaseBox (8) (signedSample 15) = .ok cellBox15 :=
  corePhase3

private def cellBox16 : Rectangle := coreBox4
private theorem step16 : phaseBox (8) (signedSample 16) = .ok cellBox16 :=
  corePhase4

private def cellBox17 : Rectangle := coreBox5
private theorem step17 : phaseBox (8) (signedSample 17) = .ok cellBox17 :=
  corePhase5

private def cellBox18 : Rectangle := coreBox6
private theorem step18 : phaseBox (8) (signedSample 18) = .ok cellBox18 :=
  corePhase6

private def cellBox19 : Rectangle := coreBox7
private theorem step19 : phaseBox (8) (signedSample 19) = .ok cellBox19 :=
  corePhase7

private def cellBox20 : Rectangle := coreBox8
private theorem step20 : phaseBox (8) (signedSample 20) = .ok cellBox20 :=
  corePhase8

private def cellBox21 : Rectangle := coreBox9
private theorem step21 : phaseBox (8) (signedSample 21) = .ok cellBox21 :=
  corePhase9

private def cellBox22 : Rectangle := coreBox10
private theorem step22 : phaseBox (8) (signedSample 22) = .ok cellBox22 :=
  corePhase10

private def cellBox23 : Rectangle := coreBox11
private theorem step23 : phaseBox (8) (signedSample 23) = .ok cellBox23 :=
  corePhase11

def phaseRows : List Rectangle := [cellBox0,
  cellBox1,
  cellBox2,
  cellBox3,
  cellBox4,
  cellBox5,
  cellBox6,
  cellBox7,
  cellBox8,
  cellBox9,
  cellBox10,
  cellBox11,
  cellBox12,
  cellBox13,
  cellBox14,
  cellBox15,
  cellBox16,
  cellBox17,
  cellBox18,
  cellBox19,
  cellBox20,
  cellBox21,
  cellBox22,
  cellBox23]

theorem checkedPhaseTape :
    AcceptedTape (· + 1) (fun j => phaseBox (8) (signedSample j)) 0 phaseRows :=
  .cons step0 (
  .cons step1 (
  .cons step2 (
  .cons step3 (
  .cons step4 (
  .cons step5 (
  .cons step6 (
  .cons step7 (
  .cons step8 (
  .cons step9 (
  .cons step10 (
  .cons step11 (
  .cons step12 (
  .cons step13 (
  .cons step14 (
  .cons step15 (
  .cons step16 (
  .cons step17 (
  .cons step18 (
  .cons step19 (
  .cons step20 (
  .cons step21 (
  .cons step22 (
  .cons step23 (
  .nil 24))))))))))))))))))))))))

end KiwiLean.R400.Generated.PhaseP8
