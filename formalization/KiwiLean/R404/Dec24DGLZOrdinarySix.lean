import KiwiLean.R404.Dec24DGLZHexSix
import KiwiLean.R404.Dec24CriticalSixUnitAnnulus
/-! DGLZ §2.4 (2.3), Lemma 2.6(3) and Remark 2.7: p₆(r,s) is
the probability of six DISJOINT paths not all of the same colour.  The
inner radius may diverge; the upper power as r/s→0 is 2+β for some β>0.
The v1 of Lemma 2.6(3) prints the inverse sign and the prose before the
last display of Remark 2.7 inverts the ratio. Its display gives the needed
p₆ ≤ (r/s)^(2+c), in the small inner/outer-ratio direction verified by
(2.7) and the four-red/two-blue use on pp. 37–38. Camia–Newman, *The Full Scaling Limit* (2006),
Lemma 6.1, proof (11), is an independent direct source for the ordinary
mixed-six bound, with correct radii and sign.
Only one pair of physical circles is tested before translating the witnesses. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock
open scoped ENNReal Topology

def PublishedHexSix (D:ℝ→Set Site)(κ r₀ β:ℝ):Prop :=
  ∀ r s : ℝ, r₀ ≤ r → 0 < r → r < s → r/s ≤ κ →
    (siteLaw KiwiLean.R398.Arm.critical).real (hexSix (D r) (D s))≤(r/s)^(2+β)

theorem ordinary_six_from_discrete_circles {D:ℝ→Set Site}{C κ r₀ β:ℝ}
    (domains:DiskDomains D C)(kp:0<κ)(bp:0<β)(source:PublishedHexSix D κ r₀ β):
    ∃ B:ℝ,0<B ∧ CriticalSix B β := by
  let L:=max 8 (4/κ)
  have L8:(8:ℝ)≤L:=le_max_left _ _
  have Lp:0<L:=by linarith only [L8]
  have ep:0≤2+β:=by linarith only [bp]
  refine ⟨L^(2+β),Real.rpow_pos_of_pos Lp _,six_at_unit_disk ?_⟩
  intro a ap _upper
  by_cases long:L*a<1
  · have small:a<1/8:=by nlinarith only [mul_le_mul_of_nonneg_right L8 ap.le,long]
    have factor:4/κ*a<1:=(mul_le_mul_of_nonneg_right (le_max_right _ _) ap.le).trans_lt long
    have frac:4*a≤κ:=by
      have h:=mul_lt_mul_of_pos_left factor kp
      rw [←mul_assoc] at h
      have e:κ*(4/κ)=4:=by field_simp
      rw [e,mul_one] at h
      exact h.le
    have top:Tendsto (fun R:ℝ=>(2*a)*R) atTop atTop:=tendsto_id.const_mul_atTop (by positivity)
    filter_upwards [six_in_published_hex domains ap small,top.eventually_ge_atTop r₀,eventually_gt_atTop (0:ℝ)] with R inc cutoff rp
    have eq: ((2*a)*R)/((1/2:ℝ)*R)=4*a:=by field_simp [rp.ne']; ring
    have ss:2*a<1/2:=by linarith only [small]
    have H:=source _ _ cutoff (mul_pos (by positivity) rp) (mul_lt_mul_of_pos_right ss rp) (eq.trans_le frac)
    rw [eq,Real.mul_rpow (by norm_num:0≤(4:ℝ)) ap.le] at H
    exact (measureReal_mono inc).trans (H.trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) (by linarith only [L8]) ep) (Real.rpow_nonneg ap.le _)))
  · filter_upwards with R
    have h:1≤L*a:=le_of_not_gt long
    have H:=Real.one_le_rpow h ep
    rw [Real.mul_rpow Lp.le ap.le] at H
    exact measureReal_le_one.trans H
#print axioms ordinary_six_from_discrete_circles
end KiwiLean.R404.Triangular.OrdinaryArms
