import KiwiLean.P5a.Restart
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-! The first marked increment generates a finite-mean restart clock.
No joint assumptions on the mark and the increment at one time are needed. -/
namespace KiwiLean.P5a.Renewal
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
noncomputable section

variable {A : Type*} [MeasurableSpace A] {μ : Measure (ℕ → A)}
  {G : Set A}

open Classical in
def first (G : Set A) (ω : ℕ → A) : ℕ :=
  if h : ∃ i, ω i ∈ G then Nat.find h + 1 else 0

def misses (G : Set A) (n : ℕ) : Set (ℕ → A) :=
  ⋂ i ∈ range n, (fun ω : ℕ → A ↦ ω i) ⁻¹' Gᶜ

omit [MeasurableSpace A] in
theorem mem_misses {n : ℕ} {ω : ℕ → A} :
    ω ∈ misses G n ↔ ∀ i < n, ω i ∉ G := by
  simp [misses]

omit [MeasurableSpace A] in
theorem first_iff {k : ℕ} {ω : ℕ → A} :
    first G ω = k+1 ↔ ω ∈ misses G k ∧ ω k ∈ G := by
  classical
  rw [first,mem_misses]
  split
  next h =>
    rw [Nat.add_right_cancel_iff]
    constructor
    · rintro rfl
      exact ⟨fun _ hi ↦ Nat.find_min h hi,Nat.find_spec h⟩
    · rintro ⟨hm,hk⟩
      exact le_antisymm (Nat.find_min' h hk)
        (le_of_not_gt (fun hn ↦ hm _ hn (Nat.find_spec h)))
  next h =>
    exact iff_of_false (by omega) (fun H ↦ h ⟨k,H.2⟩)

omit [MeasurableSpace A] in
theorem first_eq_zero {ω : ℕ → A} :
    first G ω = 0 ↔ ∀ i, ω i ∉ G := by
  classical
  unfold first
  split
  next h => exact iff_of_false (by omega) (by obtain ⟨i,hi⟩ := h; exact fun h₀ ↦ h₀ i hi)
  next h => exact iff_of_true rfl (fun i hi ↦ h ⟨i,hi⟩)

theorem measurable_misses (hg : MeasurableSet G) (n : ℕ) : MeasurableSet (misses G n) :=
  MeasurableSet.biInter (countable_toSet (range n))
    (fun i _ ↦ hg.compl.preimage (measurable_pi_apply i))

theorem measurable_first (hg : MeasurableSet G) : Measurable (first G) := by
  apply measurable_to_countable'
  rintro (_|k)
  · have he : first G ⁻¹' {0} = ⋂ i, (fun ω : ℕ → A ↦ ω i) ⁻¹' Gᶜ := by
      ext ω
      simp only [Set.mem_preimage,Set.mem_singleton_iff,first_eq_zero,Set.mem_iInter,
        Set.mem_compl_iff]
    rw [he]
    exact MeasurableSet.iInter (fun i ↦ hg.compl.preimage (measurable_pi_apply i))
  · have he : first G ⁻¹' {k+1} = misses G k ∩ (fun ω : ℕ → A ↦ ω k) ⁻¹' G := by
      ext ω
      exact first_iff
    rw [he]
    exact (measurable_misses hg k).inter (hg.preimage (measurable_pi_apply k))

def missProb (μ : Measure (ℕ → A)) (G : Set A) : ℝ := μ.real {ω | ω 0 ∉ G}

theorem PathLaw.misses_mass (h : PathLaw μ) (hg : MeasurableSet G) (n : ℕ) :
    μ.real (misses G n) = missProb μ G ^ n := by
  have he (i : ℕ) : μ ((fun ω : ℕ → A ↦ ω i) ⁻¹' Gᶜ) = μ {ω | ω 0 ∉ G} :=
    (h.law i 0).measure_mem_eq hg.compl
  rw [measureReal_def,misses,h.indep.measure_inter_preimage_eq_mul (range n)
    (sets := fun _ ↦ Gᶜ) (fun _ _ ↦ hg.compl)]
  simp only [he,prod_const,card_range,ENNReal.toReal_pow,missProb,measureReal_def]

variable [IsProbabilityMeasure μ]

theorem PathLaw.first_pos (h : PathLaw μ) (hg : MeasurableSet G)
    (hq : missProb μ G < 1) : ∀ᵐ ω ∂μ, 0 < first G ω := by
  have hq₀ : 0 ≤ missProb μ G := measureReal_nonneg
  rw [ae_iff,← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq)
  refine Eventually.of_forall (fun n ↦ ?_)
  rw [← h.misses_mass hg n]
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro ω hω
  exact mem_misses.mpr (fun i _ ↦ first_eq_zero.mp (Nat.eq_zero_of_not_pos hω) i)

theorem PathLaw.first_mean (h : PathLaw μ) (hg : MeasurableSet G) (hq : missProb μ G < 1) :
    Integrable (fun ω ↦ (first G ω:ℝ)) μ ∧
      (∫ ω, (first G ω:ℝ) ∂μ) = (1-missProb μ G)⁻¹ := by
  let F (i : ℕ) := (misses G i).indicator (fun _ ↦ (1:ℝ))
  have hi (i) : Integrable (F i) μ := (integrable_const _).indicator (measurable_misses hg i)
  have he (i) : (∫ ω, F i ω ∂μ) = missProb μ G ^ i :=
    (integral_indicator_one (measurable_misses hg i)).trans (h.misses_mass hg i)
  have hq₀ : 0 ≤ missProb μ G := measureReal_nonneg
  have hs : Summable (fun i ↦ ∫ ω, ‖F i ω‖ ∂μ) := by
    refine (summable_geometric_of_lt_one hq₀ hq).congr (fun i ↦ ?_)
    rw [← he i]
    apply integral_congr_ae
    filter_upwards with ω
    exact (Real.norm_of_nonneg (by
      by_cases hw : ω ∈ misses G i <;> simp [F,hw] : 0 ≤ F i ω)).symm
  have eq : (∫ ω, (first G ω:ℝ) ∂μ) = (1-missProb μ G)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq₀ hq]
    refine Eq.trans ?_ ((integral_tsum_of_summable_integral_norm hi hs).symm.trans (tsum_congr he))
    apply integral_congr_ae
    filter_upwards [h.first_pos hg hq] with ω hw
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
    obtain ⟨hm,hgk⟩ := first_iff.mp hk
    rw [tsum_eq_sum (s := range (k+1))]
    · have hF (i : ℕ) (hi' : i ∈ range (k+1)) : F i ω = 1 :=
        Set.indicator_of_mem (mem_misses.mpr (fun j hj ↦
          mem_misses.mp hm j (hj.trans_le (Nat.le_of_lt_succ (mem_range.mp hi'))))) _
      rw [sum_congr rfl hF,sum_const,card_range,nsmul_eq_mul,mul_one,hk]
    · intro i hi'
      have hki : k < i := le_of_not_gt (mt mem_range.mpr hi')
      exact Set.indicator_of_notMem (fun hh ↦ mem_misses.mp hh k hki hgk) _
  refine ⟨?_,eq⟩
  by_contra hn
  rw [integral_undef hn] at eq
  exact (inv_pos.mpr (sub_pos.mpr hq)).ne eq

#print axioms PathLaw.first_mean
end
end KiwiLean.P5a.Renewal
