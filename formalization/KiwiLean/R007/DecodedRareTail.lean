import KiwiLean.R007.PacketMomentTensor
import KiwiLean.R007.RawPacketEventLift
import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-! Raw all-prefix coupling moments imply quantitative exceptional-set
control in the genuinely conditioned law. The square-root price is paid
once; p-th tails therefore need only an unconditional 2p-th moment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real
open scoped ENNReal MeasureTheory

theorem packet_bill_event {S:Type*} [MeasurableSpace S]{ν μ:Measure S}
    [IsFiniteMeasure ν][IsFiniteMeasure μ]{K:ℝ≥0∞}(kf:K≠⊤)
    (bill:PacketL2Bill ν μ K)(E:Set S)(em:MeasurableSet E):
    ν.real E≤K.toReal*Real.sqrt (μ.real E):=by
  have H:=statistic_event_of_moments (μ:=μ) (ν:=ν) (h:=1) (K:=K) (by simp) kf
    (by simpa only [PacketL2Bill,one_mul] using bill) E em
  simpa only [ENNReal.toReal_one,one_mul] using H

theorem packet_bill_abs {S:Type*} [MeasurableSpace S] {ν μ:Measure S}
    [IsFiniteMeasure ν][IsFiniteMeasure μ]{K:ℝ≥0∞}(kf:K≠⊤)
    (bill:PacketL2Bill ν μ K): ν ≪ μ := by
  apply Measure.AbsolutelyContinuous.mk
  intro E me zero
  have h:=packet_bill_event kf bill E me
  have z:μ.real E=0:=by simp [Measure.real,zero]
  have z':ν.real E=0:= le_antisymm (by simpa [z] using h) measureReal_nonneg
  rw [←ofReal_measureReal (measure_ne_top ν E),z',ENNReal.ofReal_zero]

theorem normalized_packet_tail {S:Type*} [MeasurableSpace S] {ν μ:Measure S}
    [IsFiniteMeasure ν][IsFiniteMeasure μ]{K:ℝ≥0∞}(kf:K≠⊤)(bill:PacketL2Bill ν μ K)
    (F:S→ℝ) (fm:Measurable F)(fn:0≤ᵐ[μ]F)(r:ℕ)
    (I:Integrable (fun z=>F z^r) μ){B x:ℝ}(moment:(∫z,F z^r ∂μ)≤B)(hx:0<x):
    ν.real {z|x≤F z}≤K.toReal * Real.sqrt (B/x^r):=by
  let G:Set S:={z|x^r≤F z^r}
  have xpow:0<x^r:=pow_pos hx r
  have M:=mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=fun z=>F z^r)
    (fn.mono (fun z h=>pow_nonneg h r)) I (x^r)
  have tail:μ.real G≤B/x^r:=(le_div_iff₀ xpow).mpr (by rw [mul_comm];exact M.trans moment)
  have bound:μ.real {z|x≤F z}≤B/x^r:=
    (measureReal_mono (fun z h=>pow_le_pow_left₀ hx.le h r) (measure_ne_top μ G)).trans tail
  exact (packet_bill_event kf bill _ (measurableSet_le measurable_const fm)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt bound) ENNReal.toReal_nonneg)

#print axioms packet_bill_abs
#print axioms normalized_packet_tail
end KiwiLean.R007.Gaussian
