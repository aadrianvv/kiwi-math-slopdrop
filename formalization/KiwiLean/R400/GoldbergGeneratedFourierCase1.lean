import KiwiLean.R400.GoldbergGeneratedSampleTape1
import KiwiLean.R400.GoldbergGeneratedMode1N10
import KiwiLean.R400.GoldbergGeneratedMode1N9
import KiwiLean.R400.GoldbergGeneratedMode1N8
import KiwiLean.R400.GoldbergGeneratedMode1N7
import KiwiLean.R400.GoldbergGeneratedMode1N6
import KiwiLean.R400.GoldbergGeneratedMode1N5
import KiwiLean.R400.GoldbergGeneratedMode1N4
import KiwiLean.R400.GoldbergGeneratedMode1N3
import KiwiLean.R400.GoldbergGeneratedMode1N2
import KiwiLean.R400.GoldbergGeneratedMode1N1
import KiwiLean.R400.GoldbergGeneratedMode1P0
import KiwiLean.R400.GoldbergGeneratedMode1P1
import KiwiLean.R400.GoldbergGeneratedMode1P2
import KiwiLean.R400.GoldbergGeneratedMode1P3
import KiwiLean.R400.GoldbergGeneratedMode1P4
import KiwiLean.R400.GoldbergGeneratedMode1P5
import KiwiLean.R400.GoldbergGeneratedMode1P6
import KiwiLean.R400.GoldbergGeneratedMode1P7
import KiwiLean.R400.GoldbergGeneratedMode1P8
import KiwiLean.R400.GoldbergGeneratedMode1P9
import KiwiLean.R400.GoldbergGeneratedMode1P10

set_option autoImplicit false
set_option Elab.async false

namespace KiwiLean.R400.Generated.FourierCase1

open IntervalReplay FourierCheck NumericTape

private theorem checkedN10 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (-10) = .ok KiwiLean.R400.Generated.Mode1N10.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1N10.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (-10)) same).trans KiwiLean.R400.Generated.Mode1N10.exactOriginalModeOnRows

private theorem checkedN9 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (-9) = .ok KiwiLean.R400.Generated.Mode1N9.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1N9.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (-9)) same).trans KiwiLean.R400.Generated.Mode1N9.exactOriginalModeOnRows

private theorem checkedN8 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (-8) = .ok KiwiLean.R400.Generated.Mode1N8.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1N8.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (-8)) same).trans KiwiLean.R400.Generated.Mode1N8.exactOriginalModeOnRows

private theorem checkedN7 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (-7) = .ok KiwiLean.R400.Generated.Mode1N7.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1N7.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (-7)) same).trans KiwiLean.R400.Generated.Mode1N7.exactOriginalModeOnRows

private theorem checkedN6 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (-6) = .ok KiwiLean.R400.Generated.Mode1N6.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1N6.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (-6)) same).trans KiwiLean.R400.Generated.Mode1N6.exactOriginalModeOnRows

private theorem checkedN5 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (-5) = .ok KiwiLean.R400.Generated.Mode1N5.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1N5.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (-5)) same).trans KiwiLean.R400.Generated.Mode1N5.exactOriginalModeOnRows

private theorem checkedN4 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (-4) = .ok KiwiLean.R400.Generated.Mode1N4.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1N4.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (-4)) same).trans KiwiLean.R400.Generated.Mode1N4.exactOriginalModeOnRows

private theorem checkedN3 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (-3) = .ok KiwiLean.R400.Generated.Mode1N3.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1N3.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (-3)) same).trans KiwiLean.R400.Generated.Mode1N3.exactOriginalModeOnRows

private theorem checkedN2 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (-2) = .ok KiwiLean.R400.Generated.Mode1N2.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1N2.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (-2)) same).trans KiwiLean.R400.Generated.Mode1N2.exactOriginalModeOnRows

private theorem checkedN1 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (-1) = .ok KiwiLean.R400.Generated.Mode1N1.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1N1.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (-1)) same).trans KiwiLean.R400.Generated.Mode1N1.exactOriginalModeOnRows

private theorem checkedP0 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (0) = .ok KiwiLean.R400.Generated.Mode1P0.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1P0.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (0)) same).trans KiwiLean.R400.Generated.Mode1P0.exactOriginalModeOnRows

private theorem checkedP1 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (1) = .ok KiwiLean.R400.Generated.Mode1P1.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1P1.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (1)) same).trans KiwiLean.R400.Generated.Mode1P1.exactOriginalModeOnRows

private theorem checkedP2 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (2) = .ok KiwiLean.R400.Generated.Mode1P2.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1P2.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (2)) same).trans KiwiLean.R400.Generated.Mode1P2.exactOriginalModeOnRows

private theorem checkedP3 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (3) = .ok KiwiLean.R400.Generated.Mode1P3.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1P3.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (3)) same).trans KiwiLean.R400.Generated.Mode1P3.exactOriginalModeOnRows

private theorem checkedP4 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (4) = .ok KiwiLean.R400.Generated.Mode1P4.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1P4.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (4)) same).trans KiwiLean.R400.Generated.Mode1P4.exactOriginalModeOnRows

private theorem checkedP5 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (5) = .ok KiwiLean.R400.Generated.Mode1P5.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1P5.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (5)) same).trans KiwiLean.R400.Generated.Mode1P5.exactOriginalModeOnRows

private theorem checkedP6 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (6) = .ok KiwiLean.R400.Generated.Mode1P6.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1P6.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (6)) same).trans KiwiLean.R400.Generated.Mode1P6.exactOriginalModeOnRows

private theorem checkedP7 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (7) = .ok KiwiLean.R400.Generated.Mode1P7.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1P7.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (7)) same).trans KiwiLean.R400.Generated.Mode1P7.exactOriginalModeOnRows

private theorem checkedP8 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (8) = .ok KiwiLean.R400.Generated.Mode1P8.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1P8.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (8)) same).trans KiwiLean.R400.Generated.Mode1P8.exactOriginalModeOnRows

private theorem checkedP9 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (9) = .ok KiwiLean.R400.Generated.Mode1P9.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1P9.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (9)) same).trans KiwiLean.R400.Generated.Mode1P9.exactOriginalModeOnRows

private theorem checkedP10 : checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows (10) = .ok KiwiLean.R400.Generated.Mode1P10.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape1.rows = KiwiLean.R400.Generated.Mode1P10.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 1 r (10)) same).trans KiwiLean.R400.Generated.Mode1P10.exactOriginalModeOnRows

def modes : List Rectangle :=
  [KiwiLean.R400.Generated.Mode1N10.literalMode,
  KiwiLean.R400.Generated.Mode1N9.literalMode,
  KiwiLean.R400.Generated.Mode1N8.literalMode,
  KiwiLean.R400.Generated.Mode1N7.literalMode,
  KiwiLean.R400.Generated.Mode1N6.literalMode,
  KiwiLean.R400.Generated.Mode1N5.literalMode,
  KiwiLean.R400.Generated.Mode1N4.literalMode,
  KiwiLean.R400.Generated.Mode1N3.literalMode,
  KiwiLean.R400.Generated.Mode1N2.literalMode,
  KiwiLean.R400.Generated.Mode1N1.literalMode,
  KiwiLean.R400.Generated.Mode1P0.literalMode,
  KiwiLean.R400.Generated.Mode1P1.literalMode,
  KiwiLean.R400.Generated.Mode1P2.literalMode,
  KiwiLean.R400.Generated.Mode1P3.literalMode,
  KiwiLean.R400.Generated.Mode1P4.literalMode,
  KiwiLean.R400.Generated.Mode1P5.literalMode,
  KiwiLean.R400.Generated.Mode1P6.literalMode,
  KiwiLean.R400.Generated.Mode1P7.literalMode,
  KiwiLean.R400.Generated.Mode1P8.literalMode,
  KiwiLean.R400.Generated.Mode1P9.literalMode,
  KiwiLean.R400.Generated.Mode1P10.literalMode]

theorem checkedModes : AcceptedTape (· + 1) (checkMode 1 KiwiLean.R400.Generated.SampleTape1.rows) (-10) modes :=
  .cons checkedN10 (
    .cons checkedN9 (
    .cons checkedN8 (
    .cons checkedN7 (
    .cons checkedN6 (
    .cons checkedN5 (
    .cons checkedN4 (
    .cons checkedN3 (
    .cons checkedN2 (
    .cons checkedN1 (
    .cons checkedP0 (
    .cons checkedP1 (
    .cons checkedP2 (
    .cons checkedP3 (
    .cons checkedP4 (
    .cons checkedP5 (
    .cons checkedP6 (
    .cons checkedP7 (
    .cons checkedP8 (
    .cons checkedP9 (
    .cons checkedP10 (
    .nil (11))))))))))))))))))))))

theorem exactOriginalFourierCase : checkFourierCase 1 = .ok modes :=
  checkFourierCase_eq_of_tapes (t := 1) (samples := KiwiLean.R400.Generated.SampleTape1.rows) (modes := modes)
    (Or.inl rfl) rfl rfl KiwiLean.R400.Generated.SampleTape1.checked checkedModes

end KiwiLean.R400.Generated.FourierCase1

#print axioms KiwiLean.R400.Generated.FourierCase1.exactOriginalFourierCase
