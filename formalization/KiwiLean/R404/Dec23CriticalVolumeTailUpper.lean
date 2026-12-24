import KiwiLean.R404.Dec23FinitePhysicalTail
import KiwiLean.R404.Dec23CriticalMaxArm
import KiwiLean.R404.TriangularClippedTail
/-! At the natural radius n^(48/91), the ordinary first clipped volume moment
and one-arm radius cost already yield the sharp upper tail. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem critical_finite_tail_upper_from_disk {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃ B:ℝ,0<B ∧ ∀ᶠ n:ℕ in atTop,finiteClusterVolumeTail critical n≤B*(n:ℝ)^(-(5/91:ℝ)):=by
  obtain ⟨K,b,Kp,_bp,arms⟩:=critical_box_arms_from_disk_limit hc lim
  let M:ℝ:=(volumeArmConstant K*(2:ℝ)^armExponent)^2*72
  have M0:0≤M:=by unfold M;positivity
  have Ap:0<K*(2:ℝ)^armExponent:=mul_pos Kp (Real.rpow_pos_of_pos (by norm_num) _)
  let scale:=fun n:ℕ=>(n:ℝ)^(1/volumeExponent)
  have grow:Tendsto scale atTop atTop:=(tendsto_rpow_atTop
    (by norm_num [volumeExponent]:(0:ℝ)<1/volumeExponent)).comp tendsto_natCast_atTop_atTop
  refine ⟨K*(2:ℝ)^armExponent+M,add_pos_of_pos_of_nonneg Ap M0,?_⟩
  filter_upwards [grow.eventually_ge_atTop 2,eventually_gt_atTop (0:ℕ)] with n r2 np
  let R:=scale n
  let r:=⌊R⌋₊
  have rp:0<R:=by change 0<scale n;linarith
  have rlo:(1:ℝ)≤R:=(by norm_num:(1:ℝ)≤2).trans r2
  have r1:0<r:=show 1≤⌊R⌋₊ from Nat.le_floor (by simpa only [Nat.cast_one] using rlo)
  have cut:(r:ℝ)≤R:=Nat.floor_le rp.le
  have halfR:R/2≤(r:ℝ):=by linarith only [Nat.lt_floor_add_one R,(show 2≤R from r2)]
  have rad:(siteLaw critical).real (terminalShell clusterRadius R)≤(K*(2:ℝ)^armExponent)*R^(-armExponent):=by
    have sub:terminalShell clusterRadius R⊆{ω|(r:ℝ≥0∞)≤clusterRadius ω}:=by
      intro ω ht
      have lower:(r:ℝ≥0∞)≤ENNReal.ofReal R:=by simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal cut
      exact lower.trans ht.1
    calc _ ≤ _ := measureReal_mono sub (measure_ne_top _ _)
         _ ≤ K*(r:ℝ)^(-armExponent):=(arms r r1).2
         _ ≤ K*(R/2)^(-armExponent):=mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (half_pos rp) halfR (by norm_num [armExponent])) Kp.le
         _ = _:=by
           rw [Real.div_rpow rp.le (by norm_num:(0:ℝ)≤2),Real.rpow_neg (by norm_num:(0:ℝ)≤2),div_inv_eq_mul]
           ring
  have raw:=integral_truncatedVolume_pow_le_clipped_scale (show 1≤R by linarith only [(show 2≤R from r2)])
    (by norm_num:(1:ℝ)≤1) (by decide:0<1) critical Kp.le (fun L h _=>(arms L h).2)
  have moment:(∫ω,truncatedVolume R ω ∂siteLaw critical)≤M*R^(volumeExponent-armExponent):=by
    simpa [M] using raw
  have card:R^volumeExponent=(n:ℝ):=by
    change ((n:ℝ)^(1/volumeExponent))^volumeExponent=_
    rw [←Real.rpow_mul (Nat.cast_nonneg _),div_mul_cancel₀ _ (by norm_num [volumeExponent]),Real.rpow_one]
  have pay:M*R^(volumeExponent-armExponent)/(n:ℝ)=M*R^(-armExponent):=by
    rw [←card,show volumeExponent-armExponent= -armExponent+volumeExponent by ring,Real.rpow_add rp]
    rw [←mul_assoc,mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos rp volumeExponent).ne']
  have endp:R^(-armExponent)=(n:ℝ)^(-(5/91:ℝ)):=by
    change ((n:ℝ)^(1/volumeExponent))^(-armExponent)=_
    rw [←Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num [armExponent,volumeExponent]
  have split:=finiteVolume_tail_le_radius_and_moment critical rp.le np 1
  simp only [pow_one] at split
  calc _ ≤ _:=split
       _ ≤ (K*(2:ℝ)^armExponent)*R^(-armExponent)+M*R^(-armExponent):=add_le_add rad
          ((div_le_div_of_nonneg_right moment (Nat.cast_nonneg _)).trans_eq pay)
       _ = _:=by rw [endp];ring

#print axioms critical_finite_tail_upper_from_disk
end KiwiLean.R404.Triangular.RecordCross
end
