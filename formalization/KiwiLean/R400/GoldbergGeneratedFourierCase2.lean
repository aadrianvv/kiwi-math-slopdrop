import KiwiLean.R400.GoldbergGeneratedSampleTape2
import KiwiLean.R400.GoldbergGeneratedMode2N10
import KiwiLean.R400.GoldbergGeneratedMode2N9
import KiwiLean.R400.GoldbergGeneratedMode2N8
import KiwiLean.R400.GoldbergGeneratedMode2N7
import KiwiLean.R400.GoldbergGeneratedMode2N6
import KiwiLean.R400.GoldbergGeneratedMode2N5
import KiwiLean.R400.GoldbergGeneratedMode2N4
import KiwiLean.R400.GoldbergGeneratedMode2N3
import KiwiLean.R400.GoldbergGeneratedMode2N2
import KiwiLean.R400.GoldbergGeneratedMode2N1
import KiwiLean.R400.GoldbergGeneratedMode2P0
import KiwiLean.R400.GoldbergGeneratedMode2P1
import KiwiLean.R400.GoldbergGeneratedMode2P2
import KiwiLean.R400.GoldbergGeneratedMode2P3
import KiwiLean.R400.GoldbergGeneratedMode2P4
import KiwiLean.R400.GoldbergGeneratedMode2P5
import KiwiLean.R400.GoldbergGeneratedMode2P6
import KiwiLean.R400.GoldbergGeneratedMode2P7
import KiwiLean.R400.GoldbergGeneratedMode2P8
import KiwiLean.R400.GoldbergGeneratedMode2P9
import KiwiLean.R400.GoldbergGeneratedMode2P10

set_option autoImplicit false
set_option Elab.async false

namespace KiwiLean.R400.Generated.FourierCase2

open IntervalReplay FourierCheck NumericTape

private theorem checkedN10 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (-10) = .ok KiwiLean.R400.Generated.Mode2N10.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2N10.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (-10)) same).trans KiwiLean.R400.Generated.Mode2N10.exactOriginalModeOnRows

private theorem checkedN9 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (-9) = .ok KiwiLean.R400.Generated.Mode2N9.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2N9.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (-9)) same).trans KiwiLean.R400.Generated.Mode2N9.exactOriginalModeOnRows

private theorem checkedN8 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (-8) = .ok KiwiLean.R400.Generated.Mode2N8.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2N8.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (-8)) same).trans KiwiLean.R400.Generated.Mode2N8.exactOriginalModeOnRows

private theorem checkedN7 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (-7) = .ok KiwiLean.R400.Generated.Mode2N7.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2N7.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (-7)) same).trans KiwiLean.R400.Generated.Mode2N7.exactOriginalModeOnRows

private theorem checkedN6 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (-6) = .ok KiwiLean.R400.Generated.Mode2N6.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2N6.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (-6)) same).trans KiwiLean.R400.Generated.Mode2N6.exactOriginalModeOnRows

private theorem checkedN5 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (-5) = .ok KiwiLean.R400.Generated.Mode2N5.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2N5.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (-5)) same).trans KiwiLean.R400.Generated.Mode2N5.exactOriginalModeOnRows

private theorem checkedN4 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (-4) = .ok KiwiLean.R400.Generated.Mode2N4.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2N4.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (-4)) same).trans KiwiLean.R400.Generated.Mode2N4.exactOriginalModeOnRows

private theorem checkedN3 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (-3) = .ok KiwiLean.R400.Generated.Mode2N3.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2N3.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (-3)) same).trans KiwiLean.R400.Generated.Mode2N3.exactOriginalModeOnRows

private theorem checkedN2 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (-2) = .ok KiwiLean.R400.Generated.Mode2N2.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2N2.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (-2)) same).trans KiwiLean.R400.Generated.Mode2N2.exactOriginalModeOnRows

private theorem checkedN1 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (-1) = .ok KiwiLean.R400.Generated.Mode2N1.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2N1.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (-1)) same).trans KiwiLean.R400.Generated.Mode2N1.exactOriginalModeOnRows

private theorem checkedP0 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (0) = .ok KiwiLean.R400.Generated.Mode2P0.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2P0.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (0)) same).trans KiwiLean.R400.Generated.Mode2P0.exactOriginalModeOnRows

private theorem checkedP1 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (1) = .ok KiwiLean.R400.Generated.Mode2P1.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2P1.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (1)) same).trans KiwiLean.R400.Generated.Mode2P1.exactOriginalModeOnRows

private theorem checkedP2 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (2) = .ok KiwiLean.R400.Generated.Mode2P2.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2P2.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (2)) same).trans KiwiLean.R400.Generated.Mode2P2.exactOriginalModeOnRows

private theorem checkedP3 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (3) = .ok KiwiLean.R400.Generated.Mode2P3.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2P3.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (3)) same).trans KiwiLean.R400.Generated.Mode2P3.exactOriginalModeOnRows

private theorem checkedP4 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (4) = .ok KiwiLean.R400.Generated.Mode2P4.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2P4.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (4)) same).trans KiwiLean.R400.Generated.Mode2P4.exactOriginalModeOnRows

private theorem checkedP5 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (5) = .ok KiwiLean.R400.Generated.Mode2P5.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2P5.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (5)) same).trans KiwiLean.R400.Generated.Mode2P5.exactOriginalModeOnRows

private theorem checkedP6 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (6) = .ok KiwiLean.R400.Generated.Mode2P6.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2P6.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (6)) same).trans KiwiLean.R400.Generated.Mode2P6.exactOriginalModeOnRows

private theorem checkedP7 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (7) = .ok KiwiLean.R400.Generated.Mode2P7.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2P7.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (7)) same).trans KiwiLean.R400.Generated.Mode2P7.exactOriginalModeOnRows

private theorem checkedP8 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (8) = .ok KiwiLean.R400.Generated.Mode2P8.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2P8.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (8)) same).trans KiwiLean.R400.Generated.Mode2P8.exactOriginalModeOnRows

private theorem checkedP9 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (9) = .ok KiwiLean.R400.Generated.Mode2P9.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2P9.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (9)) same).trans KiwiLean.R400.Generated.Mode2P9.exactOriginalModeOnRows

private theorem checkedP10 : checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows (10) = .ok KiwiLean.R400.Generated.Mode2P10.literalMode := by
  have same : KiwiLean.R400.Generated.SampleTape2.rows = KiwiLean.R400.Generated.Mode2P10.sampleRows := by rfl
  exact (congrArg (fun r => checkMode 2 r (10)) same).trans KiwiLean.R400.Generated.Mode2P10.exactOriginalModeOnRows

def modes : List Rectangle :=
  [KiwiLean.R400.Generated.Mode2N10.literalMode,
  KiwiLean.R400.Generated.Mode2N9.literalMode,
  KiwiLean.R400.Generated.Mode2N8.literalMode,
  KiwiLean.R400.Generated.Mode2N7.literalMode,
  KiwiLean.R400.Generated.Mode2N6.literalMode,
  KiwiLean.R400.Generated.Mode2N5.literalMode,
  KiwiLean.R400.Generated.Mode2N4.literalMode,
  KiwiLean.R400.Generated.Mode2N3.literalMode,
  KiwiLean.R400.Generated.Mode2N2.literalMode,
  KiwiLean.R400.Generated.Mode2N1.literalMode,
  KiwiLean.R400.Generated.Mode2P0.literalMode,
  KiwiLean.R400.Generated.Mode2P1.literalMode,
  KiwiLean.R400.Generated.Mode2P2.literalMode,
  KiwiLean.R400.Generated.Mode2P3.literalMode,
  KiwiLean.R400.Generated.Mode2P4.literalMode,
  KiwiLean.R400.Generated.Mode2P5.literalMode,
  KiwiLean.R400.Generated.Mode2P6.literalMode,
  KiwiLean.R400.Generated.Mode2P7.literalMode,
  KiwiLean.R400.Generated.Mode2P8.literalMode,
  KiwiLean.R400.Generated.Mode2P9.literalMode,
  KiwiLean.R400.Generated.Mode2P10.literalMode]

theorem checkedModes : AcceptedTape (· + 1) (checkMode 2 KiwiLean.R400.Generated.SampleTape2.rows) (-10) modes :=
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

theorem exactOriginalFourierCase : checkFourierCase 2 = .ok modes :=
  checkFourierCase_eq_of_tapes (t := 2) (samples := KiwiLean.R400.Generated.SampleTape2.rows) (modes := modes)
    (Or.inr rfl) rfl rfl KiwiLean.R400.Generated.SampleTape2.checked checkedModes

end KiwiLean.R400.Generated.FourierCase2

#print axioms KiwiLean.R400.Generated.FourierCase2.exactOriginalFourierCase
