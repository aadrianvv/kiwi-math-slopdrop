import KiwiLean.R400.GoldbergFourierNumericTape
import KiwiLean.R400.GoldbergGeneratedSample1_0
import KiwiLean.R400.GoldbergGeneratedSample1_1
import KiwiLean.R400.GoldbergGeneratedSample1_2
import KiwiLean.R400.GoldbergGeneratedSample1_3
import KiwiLean.R400.GoldbergGeneratedSample1_4
import KiwiLean.R400.GoldbergGeneratedSample1_5
import KiwiLean.R400.GoldbergGeneratedSample1_6
import KiwiLean.R400.GoldbergGeneratedSample1_7
import KiwiLean.R400.GoldbergGeneratedSample1_8
import KiwiLean.R400.GoldbergGeneratedSample1_9
import KiwiLean.R400.GoldbergGeneratedSample1_10
import KiwiLean.R400.GoldbergGeneratedSample1_11
import KiwiLean.R400.GoldbergGeneratedSample1_12
import KiwiLean.R400.GoldbergGeneratedSample1_13
import KiwiLean.R400.GoldbergGeneratedSample1_14
import KiwiLean.R400.GoldbergGeneratedSample1_15
import KiwiLean.R400.GoldbergGeneratedSample1_16
import KiwiLean.R400.GoldbergGeneratedSample1_17
import KiwiLean.R400.GoldbergGeneratedSample1_18
import KiwiLean.R400.GoldbergGeneratedSample1_19
import KiwiLean.R400.GoldbergGeneratedSample1_20
import KiwiLean.R400.GoldbergGeneratedSample1_21
import KiwiLean.R400.GoldbergGeneratedSample1_22
import KiwiLean.R400.GoldbergGeneratedSample1_23

set_option autoImplicit false
set_option Elab.async false

namespace KiwiLean.R400.Generated.SampleTape1

open IntervalReplay SampleD FourierCheck NumericTape

def rows : List Rectangle :=
  [KiwiLean.R400.Generated.Sample1_0.literalSample,
  KiwiLean.R400.Generated.Sample1_1.literalSample,
  KiwiLean.R400.Generated.Sample1_2.literalSample,
  KiwiLean.R400.Generated.Sample1_3.literalSample,
  KiwiLean.R400.Generated.Sample1_4.literalSample,
  KiwiLean.R400.Generated.Sample1_5.literalSample,
  KiwiLean.R400.Generated.Sample1_6.literalSample,
  KiwiLean.R400.Generated.Sample1_7.literalSample,
  KiwiLean.R400.Generated.Sample1_8.literalSample,
  KiwiLean.R400.Generated.Sample1_9.literalSample,
  KiwiLean.R400.Generated.Sample1_10.literalSample,
  KiwiLean.R400.Generated.Sample1_11.literalSample,
  KiwiLean.R400.Generated.Sample1_12.literalSample,
  KiwiLean.R400.Generated.Sample1_13.literalSample,
  KiwiLean.R400.Generated.Sample1_14.literalSample,
  KiwiLean.R400.Generated.Sample1_15.literalSample,
  KiwiLean.R400.Generated.Sample1_16.literalSample,
  KiwiLean.R400.Generated.Sample1_17.literalSample,
  KiwiLean.R400.Generated.Sample1_18.literalSample,
  KiwiLean.R400.Generated.Sample1_19.literalSample,
  KiwiLean.R400.Generated.Sample1_20.literalSample,
  KiwiLean.R400.Generated.Sample1_21.literalSample,
  KiwiLean.R400.Generated.Sample1_22.literalSample,
  KiwiLean.R400.Generated.Sample1_23.literalSample]

theorem checked : AcceptedTape (· + 1) (fun j => sampleDBox 1 (signedSample j)) 0 rows :=
  .cons KiwiLean.R400.Generated.Sample1_0.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_1.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_2.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_3.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_4.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_5.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_6.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_7.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_8.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_9.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_10.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_11.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_12.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_13.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_14.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_15.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_16.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_17.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_18.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_19.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_20.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_21.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_22.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample1_23.exactOriginalSample (
    .nil (24)))))))))))))))))))))))))

end KiwiLean.R400.Generated.SampleTape1

#print axioms KiwiLean.R400.Generated.SampleTape1.checked
