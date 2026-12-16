import KiwiLean.R400.GoldbergFourierPhaseTape

/- Kernel-replayed numeric witness. The source of the literal data is untrusted. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000

namespace KiwiLean.R400.Generated.PhaseP1

open IntervalReplay FourierCheck NumericTape FourierSigns

private def coreBox0 : Rectangle := ⟨⟨999999999999999999999999999999999873, 1000000000000000000000000000000000190⟩,
    ⟨-190, 190⟩⟩
private theorem corePhase0 : phaseBox (1) (0) = .ok coreBox0 := by decide +kernel

private def coreBox1 : Rectangle := ⟨⟨965925826289068286749743199728897169, 965925826289068286749743199728897614⟩,
    ⟨-258819045102520762348898837624048620, -258819045102520762348898837624048084⟩⟩
private theorem corePhase1 : phaseBox (1) (1) = .ok coreBox1 := by decide +kernel

private def coreBox2 : Rectangle := ⟨⟨866025403784438646763723170752935924, 866025403784438646763723170752936511⟩,
    ⟨-500000000000000000000000000000000308, -499999999999999999999999999999999684⟩⟩
private theorem corePhase2 : phaseBox (1) (2) = .ok coreBox2 := by decide +kernel

private def coreBox3 : Rectangle := ⟨⟨707106781186547524400844362104848627, 707106781186547524400844362104849422⟩,
    ⟨-707106781186547524400844362104849502, -707106781186547524400844362104848596⟩⟩
private theorem corePhase3 : phaseBox (1) (3) = .ok coreBox3 := by decide +kernel

private def coreBox4 : Rectangle := ⟨⟨499999999999999999999999999999999525, 500000000000000000000000000000000506⟩,
    ⟨-866025403784438646763723170752936692, -866025403784438646763723170752935680⟩⟩
private theorem corePhase4 : phaseBox (1) (4) = .ok coreBox4 := by decide +kernel

private def coreBox5 : Rectangle := ⟨⟨258819045102520762348898837624047816, 258819045102520762348898837624048870⟩,
    ⟨-965925826289068286749743199728897906, -965925826289068286749743199728896828⟩⟩
private theorem corePhase5 : phaseBox (1) (5) = .ok coreBox5 := by decide +kernel

private def coreBox6 : Rectangle := ⟨⟨-605, 633⟩,
    ⟨-1000000000000000000000000000000000590, -999999999999999999999999999999999352⟩⟩
private theorem corePhase6 : phaseBox (1) (6) = .ok coreBox6 := by decide +kernel

private def coreBox7 : Rectangle := ⟨⟨-258819045102520762348898837624049100, -258819045102520762348898837624047605⟩,
    ⟨-965925826289068286749743199728898100, -965925826289068286749743199728896624⟩⟩
private theorem corePhase7 : phaseBox (1) (7) = .ok coreBox7 := by decide +kernel

private def coreBox8 : Rectangle := ⟨⟨-500000000000000000000000000000000771, -499999999999999999999999999999999195⟩,
    ⟨-866025403784438646763723170752936974, -866025403784438646763723170752935422⟩⟩
private theorem corePhase8 : phaseBox (1) (8) = .ok coreBox8 := by decide +kernel

private def coreBox9 : Rectangle := ⟨⟨-707106781186547524400844362104849891, -707106781186547524400844362104848170⟩,
    ⟨-707106781186547524400844362104849908, -707106781186547524400844362104848234⟩⟩
private theorem corePhase9 : phaseBox (1) (9) = .ok coreBox9 := by decide +kernel

private def coreBox10 : Rectangle := ⟨⟨-866025403784438646763723170752937041, -866025403784438646763723170752935287⟩,
    ⟨-500000000000000000000000000000000874, -499999999999999999999999999999999154⟩⟩
private theorem corePhase10 : phaseBox (1) (10) = .ok coreBox10 := by decide +kernel

private def coreBox11 : Rectangle := ⟨⟨-965925826289068286749743199728898241, -965925826289068286749743199728896533⟩,
    ⟨-258819045102520762348898837624049112, -258819045102520762348898837624047424⟩⟩
private theorem corePhase11 : phaseBox (1) (11) = .ok coreBox11 := by decide +kernel

private def coreBox12 : Rectangle := ⟨⟨-1000000000000000000000000000000000786, -999999999999999999999999999999999203⟩,
    ⟨-822, 762⟩⟩
private theorem corePhase12 : phaseBox (1) (12) = .ok coreBox12 := by decide +kernel

private def cellBox0 : Rectangle := mirror coreBox12
private theorem step0 : phaseBox (1) (signedSample 0) = .ok cellBox0 :=
  (phaseBox_neg_index (1) (12)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase12)

private def cellBox1 : Rectangle := mirror coreBox11
private theorem step1 : phaseBox (1) (signedSample 1) = .ok cellBox1 :=
  (phaseBox_neg_index (1) (11)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase11)

private def cellBox2 : Rectangle := mirror coreBox10
private theorem step2 : phaseBox (1) (signedSample 2) = .ok cellBox2 :=
  (phaseBox_neg_index (1) (10)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase10)

private def cellBox3 : Rectangle := mirror coreBox9
private theorem step3 : phaseBox (1) (signedSample 3) = .ok cellBox3 :=
  (phaseBox_neg_index (1) (9)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase9)

private def cellBox4 : Rectangle := mirror coreBox8
private theorem step4 : phaseBox (1) (signedSample 4) = .ok cellBox4 :=
  (phaseBox_neg_index (1) (8)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase8)

private def cellBox5 : Rectangle := mirror coreBox7
private theorem step5 : phaseBox (1) (signedSample 5) = .ok cellBox5 :=
  (phaseBox_neg_index (1) (7)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase7)

private def cellBox6 : Rectangle := mirror coreBox6
private theorem step6 : phaseBox (1) (signedSample 6) = .ok cellBox6 :=
  (phaseBox_neg_index (1) (6)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase6)

private def cellBox7 : Rectangle := mirror coreBox5
private theorem step7 : phaseBox (1) (signedSample 7) = .ok cellBox7 :=
  (phaseBox_neg_index (1) (5)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase5)

private def cellBox8 : Rectangle := mirror coreBox4
private theorem step8 : phaseBox (1) (signedSample 8) = .ok cellBox8 :=
  (phaseBox_neg_index (1) (4)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase4)

private def cellBox9 : Rectangle := mirror coreBox3
private theorem step9 : phaseBox (1) (signedSample 9) = .ok cellBox9 :=
  (phaseBox_neg_index (1) (3)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase3)

private def cellBox10 : Rectangle := mirror coreBox2
private theorem step10 : phaseBox (1) (signedSample 10) = .ok cellBox10 :=
  (phaseBox_neg_index (1) (2)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase2)

private def cellBox11 : Rectangle := mirror coreBox1
private theorem step11 : phaseBox (1) (signedSample 11) = .ok cellBox11 :=
  (phaseBox_neg_index (1) (1)).trans
    (congrArg (fun x : Except String Rectangle => x.map mirror) corePhase1)

private def cellBox12 : Rectangle := coreBox0
private theorem step12 : phaseBox (1) (signedSample 12) = .ok cellBox12 :=
  corePhase0

private def cellBox13 : Rectangle := coreBox1
private theorem step13 : phaseBox (1) (signedSample 13) = .ok cellBox13 :=
  corePhase1

private def cellBox14 : Rectangle := coreBox2
private theorem step14 : phaseBox (1) (signedSample 14) = .ok cellBox14 :=
  corePhase2

private def cellBox15 : Rectangle := coreBox3
private theorem step15 : phaseBox (1) (signedSample 15) = .ok cellBox15 :=
  corePhase3

private def cellBox16 : Rectangle := coreBox4
private theorem step16 : phaseBox (1) (signedSample 16) = .ok cellBox16 :=
  corePhase4

private def cellBox17 : Rectangle := coreBox5
private theorem step17 : phaseBox (1) (signedSample 17) = .ok cellBox17 :=
  corePhase5

private def cellBox18 : Rectangle := coreBox6
private theorem step18 : phaseBox (1) (signedSample 18) = .ok cellBox18 :=
  corePhase6

private def cellBox19 : Rectangle := coreBox7
private theorem step19 : phaseBox (1) (signedSample 19) = .ok cellBox19 :=
  corePhase7

private def cellBox20 : Rectangle := coreBox8
private theorem step20 : phaseBox (1) (signedSample 20) = .ok cellBox20 :=
  corePhase8

private def cellBox21 : Rectangle := coreBox9
private theorem step21 : phaseBox (1) (signedSample 21) = .ok cellBox21 :=
  corePhase9

private def cellBox22 : Rectangle := coreBox10
private theorem step22 : phaseBox (1) (signedSample 22) = .ok cellBox22 :=
  corePhase10

private def cellBox23 : Rectangle := coreBox11
private theorem step23 : phaseBox (1) (signedSample 23) = .ok cellBox23 :=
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
    AcceptedTape (· + 1) (fun j => phaseBox (1) (signedSample j)) 0 phaseRows :=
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

end KiwiLean.R400.Generated.PhaseP1
