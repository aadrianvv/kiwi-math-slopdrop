import KiwiLean.R404.AmplitudeDescent

/-! # A one-sided comparison of two separated radius windows

The tolerance on the first window can be divided by eight on
every sufficiently distant window. The loss of normalization can
be made as small as desired. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology
variable {N M K D T δ τ : ℝ} {Q : Quad}

def scaled (Q : Quad) := price Q * radius Q.sites ^ (5/4:ℝ)

def Supports (N τ K : ℝ) (f : Quad → ℝ) :=
  ∀ Q, Window N Q → K * (mass 1 Q.offsets - τ) ≤ f Q

theorem claim_eq (marked : MarkedQuad Q) :
    Claim δ (K*(1+T)/2) (K*(T-1)/2) Q ↔
      K * (mass 1 Q.offsets - T * decay δ Q * correction δ Q.offsets) ≤ scaled Q := by
  have rp := radius_pos marked
  rw [Claim,← sub_le_iff_le_add,barrier,barrier,decay_eq rp (5/4),rpow_neg rp.le,
    scaled,← div_le_iff₀ (by positivity)]
  unfold testWeight
  simp only [div_eq_mul_inv]
  constructor <;> intro h <;> linarith only [h]

theorem early (marked : MarkedQuad Q) (kp : 0 ≤ K) (dp : 0 < δ)
    (d2 : D ≤ 2) (tiny : 16*τ*factor δ ≤ D-1)
    (low : 8*τ ≤ T * decay δ Q) (high : T * decay δ Q ≤ 16*τ)
    (ok : D*K * (mass 1 Q.offsets - 4*τ) ≤ scaled Q) :
    Claim δ (K*(1+T)/2) (K*(T-1)/2) Q := by
  have tp : 0 ≤ τ := by linarith
  have fm : 0 ≤ factor δ := by unfold factor;positivity
  have le := (mul_le_mul_of_nonneg_right high fm).trans tiny
  have pos : 0 ≤ T * decay δ Q := by linarith
  rw [claim_eq marked]
  apply le_trans _ ok
  rw [mul_comm D K,mul_assoc K D]
  apply mul_le_mul_of_nonneg_left _ kp
  unfold correction
  linarith only [mul_le_mul_of_nonneg_right le (mass_pos 1 Q.offsets).le,
    mul_le_mul_of_nonneg_right d2 tp,low,mul_nonneg pos (mass_pos (1/2) Q.offsets).le]

theorem late (marked : MarkedQuad Q) (kp : 0 ≤ K) (tp : 0 ≤ T)
    (dp : 0 < δ) (small : T * decay δ Q ≤ τ/4)
    (ok : Claim δ (K*(1+T)/2) (K*(T-1)/2) Q) :
    K * (mass 1 Q.offsets - τ/2) ≤ scaled Q := by
  have cp : correction δ Q.offsets ≤ 2 := by
    have := mul_pos (show 0 < factor δ by unfold factor;positivity) (mass_pos 1 Q.offsets)
    unfold correction
    linarith only [this,mass_le_one (marked_apart marked) (by norm_num : (0:ℝ) ≤ 1/2)]
  apply le_trans _ ((claim_eq marked).mp ok)
  apply mul_le_mul_of_nonneg_left _ kp
  have dec : 0 ≤ decay δ Q := (exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left cp (mul_nonneg tp dec),small]

theorem tolerance (charts : DomainCharts) (d1 : 1 < D) (d2 : D ≤ 2) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ᶠ N : ℝ in atTop, ∀ᶠ M : ℝ in atTop,
      ∀ {K : ℝ}, 0 ≤ K → Supports N (4*τ) (D*K) scaled → Supports M (τ/2) K scaled := by
  obtain ⟨δ,dp,dl,ind⟩ := propagate charts
  have fp : 0 < factor δ := by unfold factor;positivity
  have pos : 0 < (D-1)/(16*factor δ) := by have := sub_pos.mpr d1;positivity
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds pos).filter_mono nhdsWithin_le_nhds] with τ tp small
  have tp : 0 < τ := tp
  have tiny : 16*τ*factor δ ≤ D-1 := by
    linarith only [(lt_div_iff₀ (by positivity)).mp small]
  have lim : Tendsto (fun N : ℝ => 8*τ*(2*N)^δ) atTop atTop :=
    ((tendsto_rpow_atTop dp).comp ((tendsto_const_mul_atTop_of_pos
      (by norm_num : (0:ℝ) < 2)).mpr tendsto_id)).const_mul_atTop (by positivity)
  filter_upwards [ind,eventually_gt_atTop (0:ℝ),lim.eventually (eventually_ge_atTop 1)]
    with N run np t1
  let T := 8*τ*(2*N)^δ
  have tp' : 0 < T := by unfold T;positivity
  have t1 : 1 ≤ T := t1
  have lim' : Tendsto (fun M : ℝ => T*M^(-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop dp).const_mul T
  filter_upwards [eventually_ge_atTop N,lim'.eventually_lt_const
    (show 0 < τ/4 by positivity)] with M nm hi
  intro K kp ok
  have base (Q : Quad) (m : Window N Q) : Claim δ (K*(1+T)/2) (K*(T-1)/2) Q := by
    have rp := radius_pos m.1
    apply early m.1 kp dp d2 tiny _ _ (ok Q m)
    · rw [decay_eq (radius_pos m.1),rpow_neg (radius_pos m.1).le,← div_eq_mul_inv]
      exact (le_div_iff₀ (by positivity)).mpr
        (mul_le_mul_of_nonneg_left (rpow_le_rpow (radius_pos m.1).le m.2.2.le dp.le) (by positivity))
    rw [decay_eq (radius_pos m.1),rpow_neg (radius_pos m.1).le,← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    unfold T
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) np.le,← mul_assoc]
    have cap : (2:ℝ)^δ ≤ 2 := by simpa using
      rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) dl
    exact mul_le_mul (by linarith only [mul_le_mul_of_nonneg_left cap tp.le])
      (rpow_le_rpow np.le m.2.1 dp.le) (by positivity) (by positivity)
  have pay := run (by positivity) (by have := sub_nonneg.mpr t1;positivity) base
  intro Q m
  apply late m.1 kp tp'.le dp _ (pay _ m.1 (nm.trans m.2.1))
  rw [decay_eq (radius_pos m.1)]
  exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (np.trans_le nm)
    m.2.1 (neg_nonpos.mpr dp.le)) tp'.le).trans hi.le

#print axioms tolerance
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
