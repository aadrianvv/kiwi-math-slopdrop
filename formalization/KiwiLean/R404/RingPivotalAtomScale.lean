import KiwiLean.R404.Dec23SquareAmplitudeFromGPS
/-! Square normalization is bounded above at order R^(-3/4) already from
the disk power law. In particular no positive *limit* for the square
experiment is used to prove uniform integrability of its pivotal masses. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalTest
open Real Set Filter Clock
open scoped ENNReal NNReal Topology
theorem atomScale_of_disk {T:ℝ→Set Site} {B d:ℝ} (h:DiskInput T B d) :
    ∃ c:ℝ,0<c ∧ ∀ᶠ R:ℝ in atTop,(atomScale R:ℝ) ≤ c*(2*R^(-(3/4:ℝ))) := by
  let l:ℝ:=(d/(2:ℝ)^(5/4:ℝ))/2
  have hd:=h.positive
  have lp:0<l:=by dsimp [l];positivity
  refine ⟨l⁻¹,inv_pos.mpr lp,?_⟩
  filter_upwards [h.control,eventually_ge_atTop (1:ℝ)] with R hc hr
  have rp:0<R:=zero_lt_one.trans_le hr
  have low:l≤fourArm R*R^(5/4:ℝ):=by simpa only [fourArm_eq hr] using hc.2.1
  have pos:0<fourArm R*R^(5/4:ℝ):=lp.trans_le low
  have e:R^(3/4:ℝ)*R^(5/4:ℝ)=R^2:=by
    rw [←rpow_add rp,show (3/4+5/4:ℝ)=2 by norm_num,rpow_two]
  have scale:(atomScale R:ℝ)= (fourArm R*R^(5/4:ℝ))⁻¹ * R^(-(3/4:ℝ)) := by
    change (R^2*fourArm R)⁻¹ = _
    rw [←e,rpow_neg rp.le,←mul_inv_rev]
    congr 1
    ring
  have q:0≤R^(-(3/4:ℝ)):=rpow_nonneg rp.le _
  rw [scale]
  calc
    _ ≤ l⁻¹*R^(-(3/4:ℝ)) := mul_le_mul_of_nonneg_right ((inv_le_inv₀ pos lp).mpr low) q
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [q]) (inv_nonneg.mpr lp.le)
#print axioms atomScale_of_disk
end KiwiLean.R404.Triangular.PivotalTest
