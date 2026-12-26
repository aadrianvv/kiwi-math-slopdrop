import KiwiLean.S0003.NewtonMinimizer
import KiwiLean.S0003.WeakKernel
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Compact stability of Newton minimizers. Optimality singles out
the angular law, so every lower semicontinuous two-point test has
its value at that law as a uniform limiting lower bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped ENNReal

variable {d : ℕ}

lemma product_limit {P : ℕ → ProbabilityMeasure (Space d)} {μ : ProbabilityMeasure (Space d)}
    (h : Tendsto P atTop (𝓝 μ)) :
    Tendsto (fun n => (P n).prod (P n)) atTop (𝓝 (μ.prod μ)) :=
  ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (h.prodMk_nhds h)

lemma cost_lsc {P : ℕ → ProbabilityMeasure (Space d)} {μ : ProbabilityMeasure (Space d)}
    (h : Tendsto P atTop (𝓝 μ)) {K : Space d × Space d → ℝ≥0∞}
    (m : LowerSemicontinuous K) :
    cost μ μ K ≤ liminf (fun n => cost (P n) (P n) K) atTop :=
  weak_lsc (product_limit h) m

lemma closed_support {P : ℕ → ProbabilityMeasure (Space d)} {μ : ProbabilityMeasure (Space d)}
    (h : Tendsto P atTop (𝓝 μ)) (s : ℝ)
    (e : ∀ᶠ n in atTop, ∀ᵐ w ∂(P n : Measure (Space d)), ‖w‖ ≤ s) :
    ∀ᵐ w ∂(μ : Measure (Space d)), ‖w‖ ≤ s := by
  let G := {w : Space d | s < ‖w‖}
  have O : IsOpen G := isOpen_lt continuous_const continuous_norm
  have B := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h O
  have L : (fun n => (P n : Measure (Space d)) G) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [e] with n hn
    simpa [G,ae_iff] using hn
  rw [liminf_congr L,liminf_const] at B
  simpa [G,ae_iff] using le_antisymm B bot_le

theorem stable_test (hd : 3 ≤ d) {K : Space d × Space d → ℝ≥0∞}
    (hK : LowerSemicontinuous K) {q : ℝ≥0∞}
    (less : q < cost (surfaceLaw 0) (surfaceLaw 0) K) :
    ∃ η ∈ Ioc (0:ℝ) 1, ∀ μ : Measure (Space d), IsProbabilityMeasure μ →
      (∀ᵐ w ∂μ, ‖w‖ ≤ 1+η) → energy μ ≤ ENNReal.ofReal (1+η) → q ≤ cost μ μ K := by
  by_contra! h
  have ru (n : ℕ) : reg n ≤ 1 := by unfold reg; exact (div_le_iff₀ (by positivity)).mpr (by simp)
  choose v prob fit low test using fun n => h (reg n) ⟨reg_pos n,ru n⟩
  let P (n : ℕ) : ProbabilityMeasure (Space d) := ⟨v n,prob n⟩
  have compact : IsCompact (closure (range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε ep
    refine ⟨Metric.closedBall 0 2,isCompact_closedBall _ _,?_⟩
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    have H : ∀ᵐ w ∂v n, w ∈ Metric.closedBall (0 : Space d) 2 := by
      filter_upwards [fit n] with w hw
      rw [Metric.mem_closedBall,dist_zero_right]
      linarith [ru n]
    exact (show (v n) _ = 0 from ae_iff.mp H).le.trans ep.le
  obtain ⟨B,_,u,us,L⟩ := compact.isSeqCompact
    (fun n => subset_closure (mem_range_self (f := P) n))
  have U : Tendsto (fun n => reg (u n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp us.tendsto_atTop
  have T : Tendsto (fun n => 1 + reg (u n)) atTop (𝓝 1) := by simpa using U.const_add 1
  have E : energy (B : Measure (Space d)) ≤ 1 := by
    have M := cost_lsc L (weight_cont (d := d)).lowerSemicontinuous
    simp only [cost_eq] at M
    have J := liminf_le_liminf (f := atTop) (Eventually.of_forall fun n => low (u n))
    exact M.trans (J.trans (by simpa using (ENNReal.tendsto_ofReal T).liminf_eq.le))
  have W : ∀ᵐ w ∂(B : Measure (Space d)), w ∈ Metric.closedBall 0 1 := by
    have Q (k : ℕ) : ∀ᵐ w ∂(B : Measure (Space d)), ‖w‖ ≤ 1+reg k := by
      refine closed_support L _ ?_
      filter_upwards [U.eventually (gt_mem_nhds (reg_pos k))] with n hn
      exact (fit (u n)).mono fun _ e => e.trans (by linarith)
    filter_upwards [ae_all_iff.mpr Q] with w hw
    rw [Metric.mem_closedBall,dist_zero_right]
    exact ge_of_tendsto T (Eventually.of_forall fun n => hw (u n))
  have M := cost_lsc L hK
  rw [ball_unique hd _ _ W E] at M
  exact less.not_ge (M.trans ((liminf_le_liminf
    (Eventually.of_forall fun n => (test (u n)).le)).trans (by rw [liminf_const])))

end Newton
end KiwiLean.S0003
