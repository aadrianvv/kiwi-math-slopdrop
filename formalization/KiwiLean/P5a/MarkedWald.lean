import KiwiLean.P5a.MarkedReduction
import KiwiLean.P5a.UpperReduction
import Mathlib.Probability.Independence.Integration

/-! A weighted first-moment identity for a geometric stopping block.
Using a weight strictly between the miss probability and one bounds
the block's second moment by Cauchy-Schwarz, with no fourth moments. -/
namespace KiwiLean.P5a.Renewal
open MeasureTheory ProbabilityTheory Filter Finset
noncomputable section

variable {A : Type*} [MeasurableSpace A] [Nonempty A] {μ : Measure (ℕ → A)}
  {G : Set A} {g : A → ℝ}

def weighted (G : Set A) (g : A → ℝ) (r : ℝ) (ω : ℕ → A) : ℝ :=
  ∑ i ∈ range (first G ω), g (ω i) / r^i

theorem PathLaw.slot_integral (h : PathLaw μ) (hg : MeasurableSet G) (hm : Measurable g)
    (i : ℕ) :
    (∫ ω, (misses G i).indicator (increments g i) ω ∂μ) =
      missProb μ G ^ i * (∫ ω, g (ω 0) ∂μ) := by
  let F := (misses G i).indicator (fun _ ↦ (1:ℝ))
  have hf : Measurable F := measurable_const.indicator (measurable_misses hg i)
  have hi : IndepFun F (increments g i) μ := by
    refine Forest.indep_of_disjoint (Classical.arbitrary A) h.indep
      (fun j ↦ measurable_pi_apply j) (Set.Iio_disjoint_Ici (le_refl i)) hf
      (hm.comp (measurable_pi_apply i)) ?_ ?_
    · intro x y he
      have hh : x ∈ misses G i ↔ y ∈ misses G i := by
        rw [mem_misses,mem_misses]
        exact forall_congr' (fun j ↦ forall_congr' (fun hj ↦ by rw [he hj]))
      by_cases hx : x ∈ misses G i
      · simp [hx,hh.mp hx]
      · simp [hx,mt hh.mpr hx]
    · intro x y he
      exact congrArg g (he (Set.mem_Ici.mpr le_rfl))
  have he : (misses G i).indicator (increments g i) = fun ω ↦ F ω * increments g i ω := by
    funext ω
    by_cases hw : ω ∈ misses G i <;> simp [F,hw]
  rw [he,hi.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable
    (hm.comp (measurable_pi_apply i)).aestronglyMeasurable]
  have h₀ : (∫ ω, F ω ∂μ) = missProb μ G ^ i :=
    (integral_indicator_one (measurable_misses hg i)).trans (h.misses_mass hg i)
  rw [h₀,((h.increments_iid hm).law i 0).integral_eq]
  rfl

variable [IsProbabilityMeasure μ]

theorem PathLaw.weighted_integral (h : PathLaw μ) (hg : MeasurableSet G)
    (hq : missProb μ G < 1) (hm : Measurable g) (hi : Integrable (increments g 0) μ)
    {r : ℝ} (hr : missProb μ G < r) :
    (∫ ω, weighted G g r ω ∂μ) =
      (1-missProb μ G/r)⁻¹ * (∫ ω, g (ω 0) ∂μ) := by
  have hq₀ : 0 ≤ missProb μ G := measureReal_nonneg
  have hr₀ := hq₀.trans_lt hr
  have ht := summable_geometric_of_lt_one (div_nonneg hq₀ hr₀.le)
    ((div_lt_one hr₀).mpr hr)
  let F (i : ℕ) (ω : ℕ → A) := (misses G i).indicator (increments g i) ω / r^i
  have hf (i : ℕ) : Integrable (F i) μ :=
    (((h.increments_iid hm).law 0 i).integrable_snd hi).indicator
      (measurable_misses hg i) |>.div_const _
  have hs : Summable fun i ↦ ∫ ω, ‖F i ω‖ ∂μ := by
    refine (ht.mul_right (∫ ω, ‖g (ω 0)‖ ∂μ)).congr (fun i ↦ ?_)
    have he : (fun ω ↦ ‖F i ω‖) = fun ω ↦
        (misses G i).indicator (increments (fun a ↦ ‖g a‖) i) ω / r^i := by
      funext ω
      unfold F
      rw [norm_div,Real.norm_of_nonneg (pow_nonneg hr₀.le i)]
      by_cases hw : ω ∈ misses G i <;> simp [hw,increments]
    rw [he,integral_div,h.slot_integral hg hm.norm,div_pow]
    ring
  have he : weighted G g r =ᵐ[μ] fun ω ↦ ∑' i, F i ω := by
    filter_upwards [h.first_pos hg hq] with ω hw
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
    obtain ⟨hn,hk'⟩ := first_iff.mp hk
    rw [weighted,hk,tsum_eq_sum (s := range (k+1))]
    · refine sum_congr rfl fun i hi' ↦ ?_
      have hx : ω ∈ misses G i := mem_misses.mpr (fun j hj ↦
        mem_misses.mp hn j (hj.trans_le (Nat.le_of_lt_succ (mem_range.mp hi'))))
      unfold F
      rw [Set.indicator_of_mem hx]
      rfl
    · intro i hi'
      have hki : k < i := le_of_not_gt (mt mem_range.mpr hi')
      have hx : ω ∉ misses G i := fun hh ↦ mem_misses.mp hh k hki hk'
      unfold F
      rw [Set.indicator_of_notMem hx,zero_div]
  rw [integral_congr_ae he,← integral_tsum_of_summable_integral_norm hf hs,
    ← tsum_geometric_of_lt_one (div_nonneg hq₀ hr₀.le) ((div_lt_one hr₀).mpr hr),
    ← ht.tsum_mul_right]
  refine tsum_congr fun i ↦ ?_
  unfold F
  rw [integral_div,h.slot_integral hg hm,div_pow]
  ring

/-- First Wald identity at the first successful label. -/
theorem PathLaw.pay_mean (h : PathLaw μ) (hg : MeasurableSet G) (hq : missProb μ G < 1)
    (hm : Measurable g) (hi : Integrable (increments g 0) μ)
    (hz : (∫ ω, g (ω 0) ∂μ) = 0) : (∫ ω, pay g G ω ∂μ) = 0 := by
  simpa only [weighted,one_pow,div_one,pay,walk,sample,increments,hz,mul_zero] using
    h.weighted_integral hg hq hm hi hq

theorem PathLaw.pay_square (h : PathLaw μ) (hg : MeasurableSet G) (hq : missProb μ G < 1)
    (hm : Measurable g) (hi : MemLp (increments g 0) 2 μ)
    (hv : 0 < ∫ ω, g (ω 0) ^ 2 ∂μ) : MemLp (pay g G) 2 μ := by
  obtain ⟨r,hr,hr'⟩ := exists_between hq
  have hr₀ := lt_of_le_of_lt (show 0 ≤ missProb μ G from measureReal_nonneg) hr
  let V := weighted G (fun a ↦ g a ^ 2) r
  have hev : (∫ ω, V ω ∂μ) = (1-missProb μ G/r)⁻¹ * (∫ ω, g (ω 0)^2 ∂μ) :=
    h.weighted_integral hg hq (hm.pow_const 2) hi.integrable_sq hr
  have hvi : Integrable V μ := by
    by_contra hn
    rw [integral_undef hn] at hev
    exact (mul_pos (inv_pos.mpr (sub_pos.mpr ((div_lt_one hr₀).mpr hr))) hv).ne hev
  apply (memLp_two_iff_integrable_sq (measurable_pay hm hg).aestronglyMeasurable).mpr
  refine (hvi.mul_const (1-r)⁻¹).mono'
    ((measurable_pay hm hg).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [h.first_pos hg hq] with ω hw
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hs : 0 < ∑ i ∈ range (first G ω), r^i :=
    sum_pos (fun i _ ↦ pow_pos hr₀ i) (nonempty_range_iff.mpr hw.ne')
  have hb : (∑ i ∈ range (first G ω), r^i) ≤ (1-r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr₀.le hr']
    exact (summable_geometric_of_lt_one hr₀.le hr').sum_le_tsum _
      (fun i _ ↦ (pow_pos hr₀ i).le)
  have hc : pay g G ω ^ 2 / (∑ i ∈ range (first G ω), r^i) ≤ V ω :=
    Finset.sq_sum_div_le_sum_sq_div (range (first G ω)) (fun i ↦ g (ω i)) (g := fun i ↦ r^i)
      (fun i _ ↦ pow_pos hr₀ i)
  exact ((div_le_iff₀ hs).mp hc).trans
    (mul_le_mul_of_nonneg_left hb ((div_nonneg (sq_nonneg _) hs.le).trans hc))

/-- The extra nondegeneracy condition holds, in particular, whenever
the good sublaw is absolutely continuous and has positive mass. -/
theorem PathLaw.marked_centered (h : PathLaw μ) (hg : MeasurableSet G)
    (hq : missProb μ G < 1) (hm : Measurable g)
    (hx : CenteredWalk (increments g) μ)
    (hnz : 0 < μ {ω | ω 0 ∈ G ∧ g (ω 0) ≠ 0}) :
    CenteredWalk (markedSums g G) μ := by
  have hs := h.pay_square hg hq hm hx.square hx.variance
  refine ⟨h.marked_iid hm hg hq,hs,h.pay_mean hg hq hm
    (hx.square.integrable (by norm_num)) hx.centered,?_⟩
  change 0 < ∫ ω, pay g G ω ^ 2 ∂μ
  refine lt_of_le_of_ne (integral_nonneg (fun _ ↦ sq_nonneg _)) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hs.integrable_sq).mp he.symm
  have hnull : μ {ω | ω 0 ∈ G ∧ g (ω 0) ≠ 0} = 0 := by
    apply nonpos_iff_eq_zero.mp
    refine le_trans (measure_mono ?_) (ae_iff.mp hz).le
    intro ω hω hzero
    have hh : first G ω = 0+1 := first_iff.mpr ⟨mem_misses.mpr (by simp),hω.1⟩
    change pay g G ω ^ 2 = 0 at hzero
    have hp : pay g G ω = g (ω 0) := by simp [pay,hh,walk,sample,increments]
    exact hω.2 (sq_eq_zero_iff.mp (hp ▸ hzero))
  exact hnz.ne hnull.symm

#print axioms PathLaw.weighted_integral
#print axioms PathLaw.marked_centered
end
end KiwiLean.P5a.Renewal
