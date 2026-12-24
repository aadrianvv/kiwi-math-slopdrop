import KiwiLean.R404.Dec23MovingDiskAmplitude
import KiwiLean.R404.Dec23MovingPositiveRecords
import KiwiLean.R404.Dec23MovingFisherFourier
import KiwiLean.R398.SharpOneArm

/-! Literal optional R398 input discharges the sole sharp disk-limit premise.
This bridge is a SOURCE checkpoint until executed with the whole pinned optional
one-arm dependency closure. Nothing here is offered as the full ranked profile. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory Filter Real KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem same_moving_disk_amplitude :
    ∃ c:ℝ,0<c ∧ ∀p:ℕ→Icc (0:ℝ) 1,
      Tendsto (fun n=>sizeObservationScale (observationArea n)*|2*(p n:ℝ)-1|) atTop (𝓝 0) →
      Tendsto (fun n:ℕ=>(n:ℝ)^armExponent*(siteLaw (p n)).real {ω|EuclideanArm (n:ℝ) ω}) atTop (𝓝 c) := by
  obtain ⟨η,c,d,hη,hc,_,_,one,_⟩:=KiwiLean.R398.sharpOneArm
  exact ⟨c,hc,fun _ h=>moving_disk_amplitude (one.limit (lt_min hη zero_lt_one)) h⟩

theorem moving_good_records : MovingGoodRecordEstimate := by
  obtain ⟨η,c,d,hη,hc,_,_,one,_⟩:=KiwiLean.R398.sharpOneArm
  exact moving_good_records_from_disk hc (one.limit (lt_min hη zero_lt_one))

theorem moving_local_difference_upper_tail_native (p:ℝ→Icc (0:ℝ) 1)
    (tiny:Tendsto (fun R:ℝ => sizeObservationScale (observationArea (803*⌊R⌋₊))*|2*(p R:ℝ)-1|) atTop (𝓝 0))
    (j:ℕ) {a:ℝ} (ha:0<a):
    ∃ B:ℝ,0≤B ∧ ∀ᶠ R:ℝ in atTop, ∀ n:ℕ, ⌊R^volumeExponent*a⌋₊≤n →
      R^(armExponent+volumeExponent*(1+(j:ℝ)))*|diff j (fullVolumeMass (p R)) n|≤B := by
  obtain ⟨η,c,d,hη,hc,_,_,one,_⟩:=KiwiLean.R398.sharpOneArm
  exact moving_local_difference_upper_tail hc (one.limit (lt_min hη zero_lt_one)) p tiny j ha

#print axioms same_moving_disk_amplitude
#print axioms moving_good_records
#print axioms moving_local_difference_upper_tail_native
end KiwiLean.R404.Triangular.RecordCross
end
