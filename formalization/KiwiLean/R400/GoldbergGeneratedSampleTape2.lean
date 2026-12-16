import KiwiLean.R400.GoldbergFourierNumericTape
import KiwiLean.R400.GoldbergGeneratedSample2_0
import KiwiLean.R400.GoldbergGeneratedSample2_1
import KiwiLean.R400.GoldbergGeneratedSample2_2
import KiwiLean.R400.GoldbergGeneratedSample2_3
import KiwiLean.R400.GoldbergGeneratedSample2_4
import KiwiLean.R400.GoldbergGeneratedSample2_5
import KiwiLean.R400.GoldbergGeneratedSample2_6
import KiwiLean.R400.GoldbergGeneratedSample2_7
import KiwiLean.R400.GoldbergGeneratedSample2_8
import KiwiLean.R400.GoldbergGeneratedSample2_9
import KiwiLean.R400.GoldbergGeneratedSample2_10
import KiwiLean.R400.GoldbergGeneratedSample2_11
import KiwiLean.R400.GoldbergGeneratedSample2_12
import KiwiLean.R400.GoldbergGeneratedSample2_13
import KiwiLean.R400.GoldbergGeneratedSample2_14
import KiwiLean.R400.GoldbergGeneratedSample2_15
import KiwiLean.R400.GoldbergGeneratedSample2_16
import KiwiLean.R400.GoldbergGeneratedSample2_17
import KiwiLean.R400.GoldbergGeneratedSample2_18
import KiwiLean.R400.GoldbergGeneratedSample2_19
import KiwiLean.R400.GoldbergGeneratedSample2_20
import KiwiLean.R400.GoldbergGeneratedSample2_21
import KiwiLean.R400.GoldbergGeneratedSample2_22
import KiwiLean.R400.GoldbergGeneratedSample2_23

set_option autoImplicit false
set_option Elab.async false

namespace KiwiLean.R400.Generated.SampleTape2

open IntervalReplay SampleD FourierCheck NumericTape

def rows : List Rectangle :=
  [KiwiLean.R400.Generated.Sample2_0.literalSample,
  KiwiLean.R400.Generated.Sample2_1.literalSample,
  KiwiLean.R400.Generated.Sample2_2.literalSample,
  KiwiLean.R400.Generated.Sample2_3.literalSample,
  KiwiLean.R400.Generated.Sample2_4.literalSample,
  KiwiLean.R400.Generated.Sample2_5.literalSample,
  KiwiLean.R400.Generated.Sample2_6.literalSample,
  KiwiLean.R400.Generated.Sample2_7.literalSample,
  KiwiLean.R400.Generated.Sample2_8.literalSample,
  KiwiLean.R400.Generated.Sample2_9.literalSample,
  KiwiLean.R400.Generated.Sample2_10.literalSample,
  KiwiLean.R400.Generated.Sample2_11.literalSample,
  KiwiLean.R400.Generated.Sample2_12.literalSample,
  KiwiLean.R400.Generated.Sample2_13.literalSample,
  KiwiLean.R400.Generated.Sample2_14.literalSample,
  KiwiLean.R400.Generated.Sample2_15.literalSample,
  KiwiLean.R400.Generated.Sample2_16.literalSample,
  KiwiLean.R400.Generated.Sample2_17.literalSample,
  KiwiLean.R400.Generated.Sample2_18.literalSample,
  KiwiLean.R400.Generated.Sample2_19.literalSample,
  KiwiLean.R400.Generated.Sample2_20.literalSample,
  KiwiLean.R400.Generated.Sample2_21.literalSample,
  KiwiLean.R400.Generated.Sample2_22.literalSample,
  KiwiLean.R400.Generated.Sample2_23.literalSample]

theorem checked : AcceptedTape (· + 1) (fun j => sampleDBox 2 (signedSample j)) 0 rows :=
  .cons KiwiLean.R400.Generated.Sample2_0.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_1.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_2.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_3.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_4.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_5.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_6.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_7.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_8.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_9.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_10.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_11.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_12.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_13.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_14.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_15.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_16.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_17.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_18.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_19.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_20.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_21.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_22.exactOriginalSample (
    .cons KiwiLean.R400.Generated.Sample2_23.exactOriginalSample (
    .nil (24)))))))))))))))))))))))))

end KiwiLean.R400.Generated.SampleTape2

#print axioms KiwiLean.R400.Generated.SampleTape2.checked
