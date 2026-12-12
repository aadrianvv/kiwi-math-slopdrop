import ScalarDiscSeries
namespace KiwiLean.P3a
open scoped BigOperators NNReal ENNReal

set_option maxHeartbeats 1500000 in
theorem analytic_disc_hasSeries (f : ℂ→ℂ) (hf : ∀ z, ‖z‖<1 → AnalyticAt ℂ f z) :
    ∃ b : ℕ→ℂ, DiscSeries f b := by
  obtain ⟨P,_,hP⟩ := hf 0 (by simp)
  refine ⟨P.coeff,?_⟩
  intro z hz
  let r : ℝ≥0 := ⟨(1+‖z‖)/2,by positivity⟩
  have hr : 0<r := by change 0<(1+‖z‖)/2; positivity
  have hr1 : (r:ℝ)<1 := by change (1+‖z‖)/2<1; linarith
  have hzr : ‖z‖<(r:ℝ) := by change ‖z‖<(1+‖z‖)/2; linarith
  have hfd : DifferentiableOn ℂ f (Metric.closedBall 0 (r:ℝ)) := by
    intro w hw
    rw [Metric.mem_closedBall,dist_zero_right] at hw
    exact (hf w (hw.trans_lt hr1)).differentiableAt.differentiableWithinAt
  have hb := hP.exchange_radius (hfd.hasFPowerSeriesOnBall hr)
  have hmem : z ∈ Metric.eball (0:ℂ) (r:ENNReal) := by
    rw [Metric.eball_coe,Metric.mem_ball,dist_zero_right]; exact hzr
  have hbS := hb.hasSum hmem
  simp only [zero_add,FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul] at hbS
  have hs : Summable (fun n => ‖P n‖*‖z‖^n) :=
    P.summable_norm_mul_pow ((by exact_mod_cast hzr : (‖z‖₊:ENNReal)<r).trans_le hb.r_le)
  refine ⟨hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_),?_⟩
  · rw [norm_mul,norm_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have H := (P n).le_opNorm (fun _ => (1:ℂ))
    simpa only [FormalMultilinearSeries.coeff,Pi.one_def,norm_one,Finset.prod_const_one,mul_one] using H
  · simpa only [mul_comm] using hbS

theorem discSeries_finset_sum {ι : Type*} (S : Finset ι) (f : ι→ℂ→ℂ) (b : ι→ℕ→ℂ)
    (h : ∀ i∈S, DiscSeries (f i) (b i)) :
    DiscSeries (fun z => ∑ i∈S,f i z) (fun n => ∑ i∈S,b i n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using discSeries_zero
  | insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    apply discSeries_add (h i (Finset.mem_insert_self _ _))
    exact ih (fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem log_one_sub_discSeries :
    DiscSeries (fun z => Complex.log (1-z)) (fun n => -(n:ℂ)⁻¹) := by
  intro z hz
  have hf (n : ℕ) : -(n:ℂ)⁻¹*z^n = -(z^n/n) := by rw [div_eq_mul_inv,neg_mul,mul_comm]
  simp_rw [hf]
  refine ⟨?_,by simpa only [neg_neg] using (Complex.hasSum_taylorSeries_neg_log hz).neg⟩
  have H := summable_geometric_of_lt_one (norm_nonneg z) hz
  refine H.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  rw [norm_neg,norm_div,norm_pow,Complex.norm_natCast]
  by_cases hn : n=0
  · simp [hn]
  · apply div_le_self (by positivity)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)

noncomputable def packetLogCoeff (E : Multiset (ℕ×ℤ)) (n : ℕ) : ℂ :=
  (E.map (fun a => (a.2:ℂ)*(if a.1∣n then -((n/a.1:ℕ):ℂ)⁻¹ else 0))).sum

theorem packetLog_discSeries (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E,0<a.1) :
    DiscSeries (packetLog E) (packetLogCoeff E) := by
  induction E using Multiset.induction_on with
  | empty => exact discSeries_zero
  | cons a E ih =>
    have H := discSeries_mul_const (a.2:ℂ)
      (discSeries_expand log_one_sub_discSeries a.1 (hE a (Multiset.mem_cons_self _ _)).ne')
    have H' := discSeries_add H (ih (fun b hb => hE b (Multiset.mem_cons_of_mem hb)))
    have hF : packetLog (a ::ₘ E) =
        (fun z => (a.2:ℂ)*Complex.log (1-z^a.1)+packetLog E z) := by
      funext z; simp only [packetLog,Multiset.map_cons,Multiset.sum_cons]
    have hC : packetLogCoeff (a ::ₘ E) =
        (fun n => (a.2:ℂ)*(if a.1∣n then -((n/a.1:ℕ):ℂ)⁻¹ else 0)+packetLogCoeff E n) := by
      funext n; simp only [packetLogCoeff,Multiset.map_cons,Multiset.sum_cons]
    rw [hF,hC]
    exact H'

theorem analytic_weighted_log_coefficients {ι : Type*} [Fintype ι] (w : ι→ℕ)
    (hw : ∀ i,0<w i) (L : ℂ→ℂ) (b : ℕ→ℂ) (hb : DiscSeries L b)
    (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E,0<a.1)
    (h : ∀ z, ‖z‖<1 → (∑ i,L (z^w i))=packetLog E z) :
    ∀ n, (∑ i, if w i∣n then b (n/w i) else 0)=packetLogCoeff E n := by
  classical
  have H := discSeries_finset_sum (Finset.univ : Finset ι) (fun i z => L (z^w i))
    (fun i n => if w i∣n then b (n/w i) else 0)
    (fun i _ => discSeries_expand hb (w i) (hw i).ne')
  exact congrFun (discSeries_coeff_unique H (packetLog_discSeries E hE) h)

#print axioms analytic_weighted_log_coefficients
end KiwiLean.P3a
