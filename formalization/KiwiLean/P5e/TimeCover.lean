import KiwiLean.P5e.JoinCount
import Mathlib.Topology.MetricSpace.CoveringNumbers

namespace KiwiLean.P5e.Visits
open Real MeasureTheory Filter Finset Metric
open scoped ENNReal NNReal Topology
noncomputable section

def timeRadius (R : ℕ) : ℝ≥0 := (R:ℝ≥0)⁻¹ ^ 2

theorem cover_timeCells {E : Set ℝ} (hE : E ⊆ Set.Icc (0:ℝ) 1) {R : ℕ} (hR : 0 < R) :
    externalCoveringNumber (timeRadius R) E ≤ ((timeCells R E).card:ℕ∞) := by
  let N := R^2
  have hn : 0 < N := by unfold N; positivity
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  let point (i : ℕ) := (i:ℝ)/N
  let C := (timeCells R E).image point
  have hC : IsCover (timeRadius R) E (↑C : Set ℝ) := by
    rw [isCover_iff_subset_iUnion_closedBall]
    intro t ht
    obtain ⟨hl,hu⟩ := hE ht
    let i := min ⌊(N:ℝ)*t⌋₊ (N-1)
    have hi : i < N := lt_of_le_of_lt (min_le_right _ _) (by omega)
    have h₁ : (i:ℝ)/N ≤ t := by
      rw [div_le_iff₀ hN,mul_comm t]
      exact (show (i:ℝ) ≤ ⌊(N:ℝ)*t⌋₊ by exact_mod_cast min_le_left _ _).trans
        (Nat.floor_le (show 0 ≤ (N:ℝ)*t from mul_nonneg hN.le hl))
    have h₂ : t ≤ ((i:ℝ)+1)/N := by
      apply (le_div_iff₀ hN).mpr
      by_cases hj : ⌊(N:ℝ)*t⌋₊ ≤ N-1
      · have hk := (Nat.lt_floor_add_one ((N:ℝ)*t)).le
        rw [mul_comm t]
        simpa [i,min_eq_left hj] using hk
      · have hk : i+1 = N := by unfold i; rw [min_eq_right (by omega)]; omega
        have hK : (i:ℝ)+1 = N := by exact_mod_cast hk
        exact (mul_le_of_le_one_left hN.le hu).trans_eq hK.symm
    have hm : i ∈ timeCells R E := by
      classical
      exact mem_filter.mpr ⟨mem_range.mpr hi,t,ht,h₁,h₂⟩
    refine Set.mem_iUnion₂.mpr ⟨point i,mem_image_of_mem _ hm,?_⟩
    change dist t (point i) ≤ (timeRadius R:ℝ)
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h₁)]
    change t-(i:ℝ)/N ≤ ((R:ℝ)⁻¹)^2
    have h' := sub_le_sub_right h₂ ((i:ℝ)/N)
    refine h'.trans_eq ?_
    have hR' : (R:ℝ) ≠ 0 := by positivity
    unfold N
    push_cast
    field_simp
    ring
  exact hC.externalCoveringNumber_le_encard.trans
    ((Set.encard_coe_eq_coe_finsetCard C).le.trans (by exact_mod_cast card_image_le))

/-- Convert the scale count into metric covering numbers. The radius
changes by only a factor two for internal rather than external covers. -/
theorem covering_on_scales {R : ℕ} (hR : 0 < R) {K c : ℝ} {E : Set ℝ}
    (hE : E ⊆ Set.Icc (0:ℝ) 1)
    (h : ∀ᶠ n : ℕ in atTop, ((timeCells (R^n) E).card:ℝ) ≤ K * exp (c*n)) :
    ∀ᶠ n : ℕ in atTop,
      (coveringNumber (2*timeRadius (R^n)) E : ℝ≥0∞) ≤ ENNReal.ofReal (K*exp (c*n)) := by
  filter_upwards [h] with n hn
  have h' := (coveringNumber_two_mul_le_externalCoveringNumber (timeRadius (R^n)) E).trans
    (cover_timeCells hE (Nat.pow_pos hR))
  have he := ENNReal.ofReal_le_ofReal hn
  exact (show (coveringNumber (2*timeRadius (R^n)) E : ℝ≥0∞) ≤
    ENNReal.ofReal ((timeCells (R^n) E).card:ℝ) by exact_mod_cast h').trans he

/-- Geometric-scale interpolation: real powers are expressed in the
bound on the ordinary covering number, not on a surrogate discrete count. -/
theorem geometric_cover {R : ℕ} (hR : 1 < R) {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    {E : Set ℝ}
    (h : ∀ᶠ n : ℕ in atTop,
      (coveringNumber (2*timeRadius (R^n)) E : ℝ≥0∞) ≤ ENNReal.ofReal (K*exp (c*n))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ η : ℝ≥0, 0 < η ∧ ∀ ε : ℝ≥0, 0 < ε → ε < η →
      (coveringNumber ε E : ℝ≥0∞) ≤
        ENNReal.ofReal (C * ((ε:ℝ)⁻¹)^(c/(2*log (R:ℝ)))) := by
  let α := c/(2*log (R:ℝ))
  have hr : (1:ℝ) < R := by exact_mod_cast hR
  have hp : (0:ℝ) < R := zero_lt_one.trans hr
  have hl := log_pos hr
  have hα : 0 ≤ α := by unfold α; positivity
  let scale (n : ℕ) : ℝ≥0 := 2*timeRadius (R^n)
  have he (n : ℕ) : (scale n:ℝ) = 2/((R:ℝ)^(2*n)) := by
    unfold scale timeRadius
    push_cast
    rw [inv_pow, ← pow_mul, Nat.mul_comm n 2, div_eq_mul_inv]
  have hpos (n : ℕ) : 0 < scale n := by
    change 0 < (scale n:ℝ)
    rw [he]
    positivity
  have hdec : Antitone scale := by
    intro i j hij
    change (scale j:ℝ) ≤ (scale i:ℝ)
    rw [he,he]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hr.le (by omega))
  have ht : Tendsto (fun n : ℕ => (scale n:ℝ)) atTop (𝓝 0) := by
    have hu : (R:ℝ)⁻¹^2 < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hr) (by norm_num)
    have hν := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (R:ℝ)⁻¹^2 by positivity) hu).const_mul 2
    simpa only [he,div_eq_mul_inv,inv_pow,pow_mul,mul_zero] using hν
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨K*(2*(R:ℝ)^2)^α,by positivity,scale N,hpos N,?_⟩
  intro ε hε hsmall
  have hex : ∃ n, scale n ≤ ε := by
    obtain ⟨n,hn⟩ := (ht.eventually_lt_const (show (0:ℝ) < ε from hε)).exists
    exact ⟨n,hn.le⟩
  let n := Nat.find hex
  have hne : scale n ≤ ε := Nat.find_spec hex
  have hlt : N < n := by
    by_contra! hle
    exact (not_le_of_gt hsmall) ((hdec hle).trans hne)
  have hnp : 0 < n := by omega
  have hpre : ε < scale (n-1) := lt_of_not_ge (Nat.find_min hex (by omega))
  have hep : 0 < (ε:ℝ) := hε
  have hmul : (R:ℝ)^(2*n) ≤ (2*(R:ℝ)^2)*(ε:ℝ)⁻¹ := by
    have h' : (ε:ℝ)*((R:ℝ)^(2*(n-1))) ≤ 2 := by
      have hh : (ε:ℝ) ≤ (scale (n-1):ℝ) := hpre.le
      rw [he] at hh
      exact (le_div_iff₀ (by positivity)).mp hh
    rw [show 2*n = 2 + 2*(n-1) by omega,pow_add,← div_eq_mul_inv,le_div_iff₀ hep]
    nlinarith only [mul_le_mul_of_nonneg_left h' (sq_nonneg (R:ℝ))]
  have hf : exp (c*n) = ((R:ℝ)^(2*n))^α := by
    rw [rpow_def_of_pos (by positivity),log_pow]
    congr 1
    unfold α
    push_cast
    field_simp [hl.ne']
  have hb : K*exp (c*n) ≤ K*(2*(R:ℝ)^2)^α * ((ε:ℝ)⁻¹)^α := by
    rw [hf,mul_assoc,← mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hmul hα) hK
  exact ((show (coveringNumber ε E : ℝ≥0∞) ≤ coveringNumber (scale n) E by
    exact_mod_cast coveringNumber_anti hne).trans (hN n hlt.le)).trans
    (ENNReal.ofReal_le_ofReal hb)

/-- In the charging framework, every eligible time set has an upper
covering exponent strictly below one half. This is the upper Minkowski
bound in standard metric covering-number form. -/
theorem PlanarLaw.join_cover {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ → Plane} (H : PlanarLaw X μ)
    {R : ℕ} (hR : 1 < R) {a b : ℝ} (ha : a < log (R:ℝ)) (hb : b < log (R:ℝ))
    (eligible : Ω → Set ℝ → Prop)
    (hunit : ∀ ω E, eligible ω E → E ⊆ Set.Icc (0:ℝ) 1)
    (h : ∀ᵐ ω ∂μ, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ E : Set ℝ, eligible ω E →
      ∃ (sparse : Finset ℕ) (cover : Finset Plane),
      ((sparse.card:ℝ) ≤ A * exp (a*n)) ∧ ((cover.card:ℝ) ≤ B * exp (b*n)) ∧
      timeCells (R^n) E ⊆ sparse ∪ cover.biUnion (fun p => occupied (R^n) p (X ω))) :
    ∃ α : ℝ, 0 ≤ α ∧ α < 1/2 ∧ ∀ᵐ ω ∂μ, ∀ E : Set ℝ, eligible ω E →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ η : ℝ≥0, 0 < η ∧ ∀ ε : ℝ≥0, 0 < ε → ε < η →
        (coveringNumber ε E : ℝ≥0∞) ≤ ENNReal.ofReal (C * ((ε:ℝ)⁻¹)^α) := by
  obtain ⟨c,hc,hw⟩ := PlanarLaw.join_charge H hR ha hb eligible h
  let c' := max c 0
  have hp := log_pos (show (1:ℝ) < R by exact_mod_cast hR)
  have hc' : c' < log (R:ℝ) := max_lt_iff.mpr ⟨hc,hp⟩
  have hc0 : 0 ≤ c' := le_max_right c 0
  have hd : (0:ℝ) < 2*log (R:ℝ) := by positivity
  refine ⟨c'/(2*log (R:ℝ)),div_nonneg hc0 hd.le,(div_lt_iff₀ hd).mpr (by linarith),?_⟩
  filter_upwards [hw] with ω ho
  obtain ⟨K,hK,ht⟩ := ho
  intro E hE
  have hh : ∀ᶠ n : ℕ in atTop, ((timeCells (R^n) E).card:ℝ) ≤ K * exp (c'*n) := by
    filter_upwards [ht] with n hn
    exact (hn E hE).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left c 0) (Nat.cast_nonneg n))) hK.le)
  exact geometric_cover hR hK.le hc0 (covering_on_scales (by omega) (hunit ω E hE) hh)

#print axioms cover_timeCells
#print axioms PlanarLaw.join_cover
#print axioms geometric_cover
#print axioms covering_on_scales
end
end KiwiLean.P5e.Visits
