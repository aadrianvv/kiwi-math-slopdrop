import DiscPacketLogs
namespace KiwiLean.P3a
open scoped BigOperators NNReal ENNReal

def DiscSeries (f : ℂ→ℂ) (b : ℕ→ℂ) : Prop :=
  ∀ z, ‖z‖<1 → Summable (fun n => ‖b n*z^n‖) ∧ HasSum (fun n => b n*z^n) (f z)

theorem discSeries_asFormal {f : ℂ→ℂ} {b : ℕ→ℂ} (h : DiscSeries f b) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ b) 0 := by
  let r : ℝ≥0 := ⟨1/2, by norm_num⟩
  have hr : 0<r := by change (0:ℝ)<1/2; norm_num
  have hr1 : (r:ℝ)<1 := by change (1/2:ℝ)<1; norm_num
  let z : ℂ := (r:ℝ)
  have hz : ‖z‖=(r:ℝ) := Complex.norm_of_nonneg r.2
  have hs := (h z (hz.symm ▸ hr1)).1
  let P := FormalMultilinearSeries.ofScalars ℂ b
  have hrP : (r:ENNReal) ≤ P.radius := by
    refine P.le_radius_of_bound (∑' n, ‖b n*z^n‖) (fun n => ?_)
    have H := hs.le_tsum n (fun n _ => norm_nonneg _)
    change ‖FormalMultilinearSeries.ofScalars ℂ b n‖*(r:ℝ)^n ≤ _
    rw [FormalMultilinearSeries.ofScalars_norm]
    simpa only [norm_mul,norm_pow,hz] using H
  refine ⟨r, hrP, ENNReal.coe_pos.mpr hr, ?_⟩
  intro y hy
  rw [Metric.eball_coe,Metric.mem_ball,dist_zero_right] at hy
  have HH := (h y (hy.trans hr1)).2
  simpa only [P,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add] using HH

theorem discSeries_coeff_unique {f g : ℂ→ℂ} {b c : ℕ→ℂ} (hb : DiscSeries f b)
    (hc : DiscSeries g c) (h : ∀ z, ‖z‖<1 → f z=g z) : b=c := by
  have he : f =ᶠ[nhds 0] g := by
    have H : Metric.ball (0:ℂ) 1 ∈ nhds (0:ℂ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)
    filter_upwards [H] with z hz
    exact h z (by simpa only [Metric.mem_ball,dist_zero_right] using hz)
  exact FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((discSeries_asFormal hb).eq_formalMultilinearSeries_of_eventually (discSeries_asFormal hc) he)

theorem discSeries_add {f g : ℂ→ℂ} {b c : ℕ→ℂ} (hb : DiscSeries f b) (hc : DiscSeries g c) :
    DiscSeries (fun z => f z+g z) (fun n => b n+c n) := by
  intro z hz
  obtain ⟨hb1,hb2⟩ := hb z hz
  obtain ⟨hc1,hc2⟩ := hc z hz
  refine ⟨(hb1.add hc1).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_),?_⟩
  · rw [add_mul]; exact norm_add_le _ _
  · simpa only [add_mul] using hb2.add hc2

theorem discSeries_mul_const (a : ℂ) {f : ℂ→ℂ} {b : ℕ→ℂ} (hb : DiscSeries f b) :
    DiscSeries (fun z => a*f z) (fun n => a*b n) := by
  intro z hz
  obtain ⟨hb1,hb2⟩ := hb z hz
  simp only [mul_assoc]
  refine ⟨?_,hb2.mul_left _⟩
  simpa only [norm_mul] using hb1.mul_left ‖a‖

theorem discSeries_zero : DiscSeries (fun _ => 0) (fun _ => 0) := by
  intro z _
  simp

/-- Substitution by the k-th power inflates the coefficient indices
without needing an analytic chain rule for higher derivatives. -/
theorem discSeries_expand {f : ℂ→ℂ} {b : ℕ→ℂ} (hb : DiscSeries f b)
    (k : ℕ) (hk : k≠0) :
    DiscSeries (fun z => f (z^k)) (fun n => if k∣n then b (n/k) else 0) := by
  classical
  intro z hz
  have hzk : ‖z^k‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz hk
  let m (j : ℕ) := k*j
  have hm : Function.Injective m := fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  let T (n : ℕ) := (if k∣n then b (n/k) else 0)*z^n
  have hT (n : ℕ) : T (m n)=b n*(z^k)^n := by
    dsimp [T,m]
    rw [ite_eq_left (dvd_mul_right _ _),Nat.mul_comm k n,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk),
      Nat.mul_comm n k,pow_mul]
  have h0 (n : ℕ) (hn : n∉Set.range m) : T n=0 := by
    have H : ¬k∣n := fun ⟨j,hj⟩ => hn ⟨j,hj.symm⟩
    simp [T,H]
  refine ⟨?_,?_⟩
  · have H := (hb _ hzk).1
    have HH : Summable ((fun n => ‖T n‖) ∘ m) := by
      rw [show ((fun n => ‖T n‖) ∘ m) = _ from funext (fun n => congrArg norm (hT n))]; exact H
    change Summable (fun n => ‖T n‖)
    exact (hm.summable_iff (fun n hn => by change ‖T n‖=0; rw [h0 n hn,norm_zero])).mp HH
  · have H := (hb _ hzk).2
    have HH : HasSum (T ∘ m) (f (z^k)) := by rw [show T ∘ m = _ from funext hT]; exact H
    exact (hm.hasSum_iff h0).mp HH

#print axioms discSeries_coeff_unique
#print axioms discSeries_expand
end KiwiLean.P3a
