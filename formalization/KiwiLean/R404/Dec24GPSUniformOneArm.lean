import KiwiLean.R404.Dec24GPSOneArmCollar
/-! Global envelopes at every radius >=1 for the *same* Euclidean
one-arm law as the local reference coefficient: no separate
quasi-multiplicativity/conversion constant is assumed. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Filter Real MeasureTheory KiwiLean.R398.Arm KiwiLean.R404.Triangular
open scoped ENNReal Topology

theorem single_disk_regular_envelope {a c : ℝ} (ap : 0≤a) (cp : 0<c)
    (lim : Tendsto (fun r : ℝ=>r^a*diskProb r) atTop (𝓝 c)) :
    ∃ L M : ℝ, 0<L ∧ 0<M ∧ ∀ {r : ℝ}, 1≤r →
      L*r^(-a) ≤ diskProb r ∧ diskProb r ≤ M*r^(-a) := by
  obtain ⟨x,hx⟩:=eventually_atTop.mp ((lim.eventually (eventually_gt_nhds (half_lt_self cp))).and
    (lim.eventually (eventually_lt_nhds (show c<c+1 by linarith))))
  let d:=max x 1
  have d1 : 1≤d:=le_max_right _ _
  have xd : x≤d:=le_max_left _ _
  have dp : 0<d:=lt_of_lt_of_le zero_lt_one d1
  let L:=c/2 / d^a
  let M:=max (d^a) (c+1)
  have dpow:=Real.rpow_pos_of_pos dp a
  refine ⟨L,M,div_pos (half_pos cp) dpow,dpow.trans_le (le_max_left _ _),?_⟩
  intro r r1
  have rp : 0<r:=lt_of_lt_of_le zero_lt_one r1
  have pow:=Real.rpow_pos_of_pos rp a
  have upper : r^a*diskProb r ≤ M := by
    by_cases small:r≤d
    · exact (mul_le_of_le_one_right pow.le (show diskProb r≤1 from measureReal_le_one)).trans
        ((Real.rpow_le_rpow rp.le small ap).trans (le_max_left _ _))
    exact (hx r (xd.trans (lt_of_not_ge small).le)).2.le.trans (le_max_right _ _)
  have dr : r≤d*r := by nlinarith only [mul_le_mul_of_nonneg_right d1 rp.le]
  have low: c/2 ≤ (d*r)^a*diskProb (d*r) := (hx _ (xd.trans (le_mul_of_one_le_right dp.le r1))).1.le
  have mon : diskProb (d*r)≤diskProb r := by
    apply measureReal_mono (μ:=siteLaw critical) _ (measure_ne_top _ _)
    rintro w ⟨x,h,t⟩
    exact ⟨x,h,dr.trans t⟩
  have base : L≤r^a*diskProb r := by
    apply (div_le_iff₀ dpow).mpr
    rw [Real.mul_rpow dp.le rp.le] at low
    have H:=mul_le_mul_of_nonneg_left mon (mul_nonneg dpow.le pow.le)
    nlinarith only [low,H]
  rw [Real.rpow_neg rp.le,←div_eq_mul_inv,←div_eq_mul_inv]
  exact ⟨(div_le_iff₀ pow).mpr ((mul_comm _ _).ge.trans' base),(le_div_iff₀ pow).mpr ((mul_comm _ _).le.trans upper)⟩

theorem same_scale_arm_ratio {a c : ℝ} (ap : 0≤a) (cp : 0<c)
    (lim : Tendsto (fun r : ℝ=>r^a*diskProb r) atTop (𝓝 c)) :
    ∃ C : ℝ, 0<C ∧ ∀{t : ℝ}, 1≤t → diskProb (49*t) ≤ C*diskProb (50*t) := by
  obtain ⟨L,M,Lp,Mp,H⟩:=single_disk_regular_envelope ap cp lim
  let A:=M*(49:ℝ)^(-a)
  let B:=L*(50:ℝ)^(-a)
  have bp : 0<B:=mul_pos Lp (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨A/B,div_pos (mul_pos Mp (Real.rpow_pos_of_pos (by norm_num) _)) bp,?_⟩
  intro t ht
  have h:= (H (r:=49*t) (by linarith)).2
  have k:= (H (r:=50*t) (by linarith)).1
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤49) (by linarith : 0≤t)] at h
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤50) (by linarith : 0≤t)] at k
  have eq : A/B*(B*t^(-a))=A*t^(-a) := by field_simp
  calc diskProb (49*t) ≤ A*t^(-a) := by simpa only [A,mul_assoc] using h
       _ = A/B*(B*t^(-a)) := eq.symm
       _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [B,mul_assoc] using k)
          (div_nonneg (mul_nonneg Mp.le (Real.rpow_nonneg (by norm_num) _)) bp.le)

#print axioms single_disk_regular_envelope
#print axioms same_scale_arm_ratio
end KiwiLean.R404.GPSOccupation
end
