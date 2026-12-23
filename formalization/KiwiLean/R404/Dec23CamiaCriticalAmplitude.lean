import KiwiLean.R404.Dec23CamiaRealTail
import KiwiLean.R404.Dec23CriticalVolumeTailLower
import KiwiLean.R404.Dec23CriticalTailLeading
/-! Full finite-volume and point-mass critical amplitude. The soft-limit construction uses only the ordinary Camia multipoints; positivity and local smoothing are then attached from the independently proved true Bernoulli estimates. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem critical_amplitudes_from_camia {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (raw:CamiaWholePlaneMultipoints):
    ∃cV:ℝ,0<cV ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV) ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(96/91:ℝ)*fullVolumeMass critical n) atTop (𝓝 ((5/91:ℝ)*cV)):=by
  obtain ⟨cV,V⟩:=critical_tail_from_ordinary_multipoints hc disk raw
  obtain ⟨b,bp,L⟩:=critical_finite_tail_lower_from_disk hc disk
  have P:b≤cV:=le_of_tendsto_of_tendsto tendsto_const_nhds V (by
    filter_upwards [L,eventually_gt_atTop (0:ℕ)] with n lo pos
    have H:0<(n:ℝ):=Nat.cast_pos.mpr pos
    calc b=(n:ℝ)^(5/91:ℝ)*(b*(n:ℝ)^(-(5/91:ℝ))):=by
           rw [Real.rpow_neg H.le];field_simp [(Real.rpow_pos_of_pos H (5/91:ℝ)).ne']
         _≤_:=mul_le_mul_of_nonneg_left lo (Real.rpow_nonneg H.le _))
  exact ⟨cV,bp.trans_le P,V,by simpa only [show (1+5/91:ℝ)=96/91 by norm_num] using critical_atom_of_tail_amplitude hc disk V⟩

#print axioms critical_amplitudes_from_camia
end KiwiLean.R404.Triangular.RecordCross
end
