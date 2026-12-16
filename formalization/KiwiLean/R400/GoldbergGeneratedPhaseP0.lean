import KiwiLean.R400.GoldbergFourierPhaseTape

/- Kernel-replayed numeric witness. The source of the literal data is untrusted. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000

namespace KiwiLean.R400.Generated.PhaseP0

open IntervalReplay FourierCheck NumericTape FourierSigns

private def coreBox0 : Rectangle := ⟨⟨999999999999999999999999999999999873, 1000000000000000000000000000000000190⟩,
    ⟨-190, 190⟩⟩
private theorem corePhase0 : phaseBox (0) (0) = .ok coreBox0 := by decide +kernel

private def cellBox0 : Rectangle := coreBox0
private theorem step0 : phaseBox (0) (signedSample 0) = .ok cellBox0 :=
  (phaseBox_zero (signedSample 0)).trans corePhase0

private def cellBox1 : Rectangle := coreBox0
private theorem step1 : phaseBox (0) (signedSample 1) = .ok cellBox1 :=
  (phaseBox_zero (signedSample 1)).trans corePhase0

private def cellBox2 : Rectangle := coreBox0
private theorem step2 : phaseBox (0) (signedSample 2) = .ok cellBox2 :=
  (phaseBox_zero (signedSample 2)).trans corePhase0

private def cellBox3 : Rectangle := coreBox0
private theorem step3 : phaseBox (0) (signedSample 3) = .ok cellBox3 :=
  (phaseBox_zero (signedSample 3)).trans corePhase0

private def cellBox4 : Rectangle := coreBox0
private theorem step4 : phaseBox (0) (signedSample 4) = .ok cellBox4 :=
  (phaseBox_zero (signedSample 4)).trans corePhase0

private def cellBox5 : Rectangle := coreBox0
private theorem step5 : phaseBox (0) (signedSample 5) = .ok cellBox5 :=
  (phaseBox_zero (signedSample 5)).trans corePhase0

private def cellBox6 : Rectangle := coreBox0
private theorem step6 : phaseBox (0) (signedSample 6) = .ok cellBox6 :=
  (phaseBox_zero (signedSample 6)).trans corePhase0

private def cellBox7 : Rectangle := coreBox0
private theorem step7 : phaseBox (0) (signedSample 7) = .ok cellBox7 :=
  (phaseBox_zero (signedSample 7)).trans corePhase0

private def cellBox8 : Rectangle := coreBox0
private theorem step8 : phaseBox (0) (signedSample 8) = .ok cellBox8 :=
  (phaseBox_zero (signedSample 8)).trans corePhase0

private def cellBox9 : Rectangle := coreBox0
private theorem step9 : phaseBox (0) (signedSample 9) = .ok cellBox9 :=
  (phaseBox_zero (signedSample 9)).trans corePhase0

private def cellBox10 : Rectangle := coreBox0
private theorem step10 : phaseBox (0) (signedSample 10) = .ok cellBox10 :=
  (phaseBox_zero (signedSample 10)).trans corePhase0

private def cellBox11 : Rectangle := coreBox0
private theorem step11 : phaseBox (0) (signedSample 11) = .ok cellBox11 :=
  (phaseBox_zero (signedSample 11)).trans corePhase0

private def cellBox12 : Rectangle := coreBox0
private theorem step12 : phaseBox (0) (signedSample 12) = .ok cellBox12 :=
  (phaseBox_zero (signedSample 12)).trans corePhase0

private def cellBox13 : Rectangle := coreBox0
private theorem step13 : phaseBox (0) (signedSample 13) = .ok cellBox13 :=
  (phaseBox_zero (signedSample 13)).trans corePhase0

private def cellBox14 : Rectangle := coreBox0
private theorem step14 : phaseBox (0) (signedSample 14) = .ok cellBox14 :=
  (phaseBox_zero (signedSample 14)).trans corePhase0

private def cellBox15 : Rectangle := coreBox0
private theorem step15 : phaseBox (0) (signedSample 15) = .ok cellBox15 :=
  (phaseBox_zero (signedSample 15)).trans corePhase0

private def cellBox16 : Rectangle := coreBox0
private theorem step16 : phaseBox (0) (signedSample 16) = .ok cellBox16 :=
  (phaseBox_zero (signedSample 16)).trans corePhase0

private def cellBox17 : Rectangle := coreBox0
private theorem step17 : phaseBox (0) (signedSample 17) = .ok cellBox17 :=
  (phaseBox_zero (signedSample 17)).trans corePhase0

private def cellBox18 : Rectangle := coreBox0
private theorem step18 : phaseBox (0) (signedSample 18) = .ok cellBox18 :=
  (phaseBox_zero (signedSample 18)).trans corePhase0

private def cellBox19 : Rectangle := coreBox0
private theorem step19 : phaseBox (0) (signedSample 19) = .ok cellBox19 :=
  (phaseBox_zero (signedSample 19)).trans corePhase0

private def cellBox20 : Rectangle := coreBox0
private theorem step20 : phaseBox (0) (signedSample 20) = .ok cellBox20 :=
  (phaseBox_zero (signedSample 20)).trans corePhase0

private def cellBox21 : Rectangle := coreBox0
private theorem step21 : phaseBox (0) (signedSample 21) = .ok cellBox21 :=
  (phaseBox_zero (signedSample 21)).trans corePhase0

private def cellBox22 : Rectangle := coreBox0
private theorem step22 : phaseBox (0) (signedSample 22) = .ok cellBox22 :=
  (phaseBox_zero (signedSample 22)).trans corePhase0

private def cellBox23 : Rectangle := coreBox0
private theorem step23 : phaseBox (0) (signedSample 23) = .ok cellBox23 :=
  (phaseBox_zero (signedSample 23)).trans corePhase0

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
    AcceptedTape (· + 1) (fun j => phaseBox (0) (signedSample j)) 0 phaseRows :=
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

end KiwiLean.R400.Generated.PhaseP0
