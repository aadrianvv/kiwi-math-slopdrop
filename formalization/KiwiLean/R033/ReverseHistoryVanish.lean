import KiwiLean.R033.ReverseHistoryTight
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! No additive path survives at the remote end of the sequence of
cumulative readings. The conditional height cost is summable at an
exponentially increasing cutoff, leaving exponential decay on compacts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology

def reverseRatio : ℝ := exp (-(log 2)/4)

theorem reverseRatio_mem : reverseRatio ∈ Ioo (0:ℝ) 1 :=
  ⟨exp_pos _,exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (log_pos (by norm_num))) (by norm_num))⟩

theorem reverseClock_small (s : ℝ) : Tendsto (reverseClock s) atTop atBot := by
  apply tendsto_atBot.mpr
  intro l
  have lp := log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((s-l)/log 2)] with j hj
  unfold reverseClock
  linarith only [(div_le_iff₀ lp).mp hj]

theorem reverse_history_vanish {s : ℝ} {z : ReverseHistory}
    (tail : ∀ᶠ j in atTop, z j ∈ reverseDecay (reverseClock s j) (1/reverseRatio^j)) :
    Tendsto z atTop (𝓝 0) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K kc
  obtain ⟨l,hl⟩ := kc.bddBelow
  obtain ⟨qp,qu⟩ := reverseRatio_mem
  have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one qp.le qu).const_mul (exp ((s-l)/2))
  rw [mul_zero] at decay
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  filter_upwards [tail,(reverseClock_small s).eventually_le_atBot l,decay.eventually_lt_const ep]
    with j h small bound
  intro t ht
  have lt : l ≤ t := hl ht
  rw [dist_comm,Real.dist_eq,ContinuousMap.zero_apply,sub_zero]
  apply (h t (small.trans lt)).trans_lt
  apply lt_of_le_of_lt _ bound
  calc
    _ = exp ((s-t)/2) * reverseRatio^j := by
      rw [reverseRatio,reverseClock,← exp_nat_mul,one_div,← exp_neg,← exp_add,← exp_add]
      congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [lt])) (pow_nonneg qp.le _)

theorem reverse_history_vanish_of_price {μ : ProbabilityMeasure ReverseHistory}
    {s C : ℝ} (price : ∀ j, ∀ {D : ℝ}, 0 < D →
      (μ.map (reverseAt j) : Measure C(ℝ,ℝ)).real (reverseDecay (reverseClock s j) D)ᶜ ≤ C/D) :
    ∀ᵐ z ∂(μ : Measure ReverseHistory), Tendsto z atTop (𝓝 0) := by
  let M := (μ : Measure ReverseHistory)
  let A := fun j => reverseAt j ⁻¹' (reverseDecay (reverseClock s j) (1/reverseRatio^j))ᶜ
  obtain ⟨qp,qu⟩ := reverseRatio_mem
  have cost (j : ℕ) : M.real (A j) ≤ C * reverseRatio^j := by
    have G := price j (by positivity : 0 < 1 / reverseRatio^j)
    rw [measureReal_def,ProbabilityMeasure.map_apply' μ
      (reverseAt_continuous j).measurable.aemeasurable (reverseDecay_closed _ _).measurableSet.compl,
      one_div,div_inv_eq_mul] at G
    simpa only [M, A, one_div, measureReal_def] using G
  have fin : (∑' j, M (A j)) ≠ ∞ := by
    have S : Summable (fun j => M.real (A j)) :=
      Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
        cost ((summable_geometric_of_lt_one qp.le qu).mul_left C)
    have eq : (∑' j, ENNReal.ofReal (M.real (A j))) = ∑' j, M (A j) :=
      tsum_congr fun j => ofReal_measureReal (measure_ne_top M (A j))
    rw [← eq]
    exact S.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem fin] with z h
  apply reverse_history_vanish (s:=s)
  filter_upwards [h] with j hj
  exact not_not.mp hj

theorem reverse_history_small_ae {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory} {μ : ProbabilityMeasure ReverseHistory}
    {s : ℝ} {f : ℝ → ℝ} (obs : ExpandingReverseWindows F P s f) (weak : Tendsto P atTop (𝓝 μ)) :
    ∀ᵐ z ∂(μ : Measure ReverseHistory), Tendsto z atTop (𝓝 0) := by
  obtain ⟨C,_,L⟩ := reverse_decay_limit F
  apply reverse_history_vanish_of_price (s:=s) (C:=C)
  intro j D dp
  have H := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P μ weak
    (reverseAt_continuous j)
  exact L (s := reverseClock s j) H ((obs j 0 le_rfl).mono
    (fun _ h => ⟨f,0,h⟩)) dp

#print axioms reverse_history_small_ae
end KiwiLean.R033
