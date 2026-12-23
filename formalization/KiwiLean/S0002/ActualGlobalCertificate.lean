import KiwiLean.S0002.ActualChartCertificate
import KiwiLean.S0002.FrameTransfer

/-! True uniform positive second variation for every orthonormal frame
and every absolutely continuous antiperiodic normal profile. -/
namespace KiwiLean.S0002.PhysicalFourier
open Real MeasureTheory Jacobi Spectral CircleLaurent
noncomputable section

theorem all_frames_q_ge_one_sixth (e g n : Vec) (he : StereographicFrame.dot e e=1) (hg : StereographicFrame.dot g g=1) (hn : StereographicFrame.dot n n=1)
    (heg : StereographicFrame.dot e g=0) (hen : StereographicFrame.dot e n=0) (hgn : StereographicFrame.dot g n=0) : 1/6 ≤ qStar e g n :=
  all_frame_lower_of_chart PackedQSemantic.chart_qStar_ge_one_sixth e g n he hg hn heg hen hgn

theorem unrestricted_second_variation_ge_pi_over_six (e g n : Vec)
    (he : StereographicFrame.dot e e=1) (hg : StereographicFrame.dot g g=1) (hn : StereographicFrame.dot n n=1)
    (heg : StereographicFrame.dot e g=0) (hen : StereographicFrame.dot e n=0) (hgn : StereographicFrame.dot g n=0)
    (η : ℝ→ℝ) (ha : AbsolutelyContinuousOnInterval η 0 period) (hd : MemLp (deriv η) 2 dμ)
    (ho : Function.Antiperiodic η π) :
    π/6 ≤ Q (physicalF e g)+action (forcing (physicalA e g n)) η (deriv η) := by
  have H := mul_le_mul_of_nonneg_left (all_frames_q_ge_one_sixth e g n he hg hn heg hen hgn) pi_pos.le
  exact (show π/6≤π*qStar e g n by linarith only [H]).trans (actual_second_variation_lower e g n η ha hd ho)

#print axioms all_frames_q_ge_one_sixth
#print axioms unrestricted_second_variation_ge_pi_over_six
end
end KiwiLean.S0002.PhysicalFourier
