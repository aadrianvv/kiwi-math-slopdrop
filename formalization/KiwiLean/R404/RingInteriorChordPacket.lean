import KiwiLean.R398.PeelChord
/-! An angular chord near an interior boundary mark cannot wrap around the
chosen chart cut. Uniformly valid for all marks in the compact interior of
a fixed bank, including near (but not at) either endpoint of the chart. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary
open Set Real Metric
theorem angular_chord_in_same_packet {t θ b H:ℝ}
    (tt:0≤t)(tu:t≤2*π)(left:H≤θ)(right:θ≤2*π-H)(gap:2*b<H)
    (close:dist (direction t) (direction θ)≤b): |t-θ|≤2*b:=by
  by_cases near:|t-θ|≤π
  · exact (lower near).trans (mul_le_mul_of_nonneg_left close (by norm_num))
  have pos:0≤b:=(dist_nonneg.trans close)
  have hp:0<H:=by linarith only [pos,gap]
  rcases le_total t θ with lo|hi
  · have far:π<θ-t:=by simpa only [abs_of_nonpos (sub_nonpos.mpr lo),neg_sub] using lt_of_not_ge near
    have d:0≤t+2*π-θ:=by linarith only [tt,right,hp]
    have w:|t+2*π-θ|≤π:=by rw [abs_of_nonneg d];linarith only [far]
    have u:=lower w
    rw [periodic t,abs_of_nonneg d] at u
    linarith only [u,close,gap,right,tt]
  have far:π<t-θ:=by simpa only [abs_of_nonneg (sub_nonneg.mpr hi)] using lt_of_not_ge near
  have d:0≤θ+2*π-t:=by linarith only [tu,left,hp]
  have w:|θ+2*π-t|≤π:=by rw [abs_of_nonneg d];linarith only [far]
  have u:=lower w
  rw [periodic θ,abs_of_nonneg d,dist_comm (direction θ) (direction t)] at u
  linarith only [u,close,gap,left,tu]
#print axioms angular_chord_in_same_packet
end KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary
