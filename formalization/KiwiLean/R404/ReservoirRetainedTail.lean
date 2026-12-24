import KiwiLean.R404.ReservoirMassLimit
import KiwiLean.R404.ReservoirArcBounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The retained characteristic factor controls an outer interval of
arbitrary length. The change of scale costs only the real standard deviation. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Complex Finset
open scoped ENNReal BigOperators Topology

namespace KiwiLean.R404

theorem retained_tail_integral_tendsto
    (F : ℕ → ℝ → ℝ) (s : ℕ → ℝ) (g : ℝ → ℝ) (hg : Integrable g)
    {C q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hs : ∀ k, 0 < s k) (hsize : ∀ k, s k ≤ C*((k:ℝ)+1))
    (hMeas : ∀ k, AEStronglyMeasurable (F k))
    (hBound : ∀ k z, ‖F k z‖ ≤ q^k * ‖g (z/s k)‖) :
    Tendsto (fun k => ∫ z, F k z) atTop (𝓝 0) := by
  have ht (k : ℕ) : Integrable (fun z => q^k * ‖g (z/s k)‖) :=
    ((hg.comp_div (hs k).ne').norm).const_mul _
  have hf (k : ℕ) : Integrable (F k) :=
    (ht k).mono' (hMeas k) (ae_of_all _ (hBound k))
  have hg0 : 0 ≤ ∫ z, ‖g z‖ := integral_nonneg fun _ => norm_nonneg _
  have hu (k : ℕ) : ‖∫ z, F k z‖ ≤
      C*((k:ℝ)+1)*q^k * ∫ z, ‖g z‖ := by
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono (hf k).norm (ht k) (hBound k)).trans ?_)
    rw [integral_const_mul, Measure.integral_comp_div (fun z => ‖g z‖) (s k)]
    rw [abs_of_pos (hs k),smul_eq_mul]
    calc
      _ = (s k) * q^k * (∫ z, ‖g z‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hsize k) (pow_nonneg hq _)) hg0
  have hq0 : Tendsto (fun k : ℕ => q^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1
  have hqk := tendsto_self_mul_const_pow_of_lt_one hq hq1
  have H := ((hqk.add hq0).const_mul C).mul
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => ∫ z, ‖g z‖) atTop (𝓝 (∫ z, ‖g z‖)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun k => norm_nonneg _) hu ?_
  simp only [add_zero,mul_zero,zero_mul] at H
  exact H.congr' (Eventually.of_forall fun k => by dsimp; ring)

#print axioms retained_tail_integral_tendsto


variable {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (ν : ∀ k, ι k → Measure ℕ) [∀ k i, IsProbabilityMeasure (ν k i)]

theorem reservoir_scaled_mass_from_split_gap
    (c : ∀ k, ι k → ℝ) (n : ℕ → ℕ) (s L : ℕ → ℝ)
    (anchor : ∀ k, ι k) (g : ℝ → ℝ) (hg : Integrable g)
    {a B C q : ℝ} (ha : 0 < a) (hB : 0 < B) (hq : 0 ≤ q) (hq1 : q < 1)
    (hs : ∀ k, 0 < s k) (hL : ∀ k, 0 < L k) (hπ : ∀ k, 1 ≤ Real.pi * L k)
    (hdiv : Tendsto s atTop atTop)
    (hcard : ∀ k, Fintype.card (ι k) = k+1)
    (hsize : ∀ k, (s k)^2 ≤ B * (Fintype.card (ι k):ℝ))
    (hlin : ∀ k, s k ≤ C*((k:ℝ)+1))
    (hNear : ∀ k i u, |u| ≤ 1 →
      ‖centeredPhaseMean (ν k i) (u/L k) (c k i)‖ ≤ 1 - a*u^2)
    (hFar : ∀ k i u, i ≠ anchor k → 1 ≤ |u| → |u| ≤ Real.pi*L k →
      ‖centeredPhaseMean (ν k i) (u/L k) (c k i)‖ ≤ q)
    (hRetain : ∀ k u, 1 ≤ |u| → |u| ≤ Real.pi*L k →
      ‖centeredPhaseMean (ν k (anchor k)) (u/L k) (c k (anchor k))‖ ≤ ‖g u‖)
    (hmean : ∀ k, ∑ i,c k i = (n k:ℝ))
    (hint : ∀ k, IntegrableOn (standardizedKernel ν c (fun j => s j * L j) k)
      (fullFrequency (fun j => s j * L j) k))
    (hLocal : ∀ z, Tendsto (fun k => standardizedKernel ν c (fun j => s j * L j) k z)
      atTop (𝓝 (Real.exp (-(z^2/2)):ℂ))) :
    Tendsto (fun k => (s k * L k) * reservoirProductMass (ν k) (n k)) atTop
      (𝓝 (Real.sqrt (2*Real.pi)/(2*Real.pi))) := by
  classical
  let S (k : ℕ) := s k * L k
  have hS (k : ℕ) : 0 < S k := mul_pos (hs k) (hL k)
  have hFreq (k : ℕ) : s k ≤ Real.pi * S k := by
    have H := mul_le_mul_of_nonneg_left (hπ k) (hs k).le
    rw [mul_one] at H
    exact H.trans_eq (by dsimp [S]; ring)
  have hsub (k : ℕ) : mainFrequency s k ⊆ fullFrequency S k :=
    fun z hz => ⟨by linarith only [hFreq k,hz.1], hz.2.trans (hFreq k)⟩
  have hMain : Tendsto (fun k => ∫ z, mainArcReal ν c S s k z) atTop
      (𝓝 (Real.sqrt (2*Real.pi))) := by
    apply reservoir_gaussian_main_arc _ (div_pos ha hB)
    · intro k
      exact ((integrable_indicator_iff measurableSet_Ioc).mpr
        (((hint k).mono_set (hsub k)).re)).aestronglyMeasurable
    · intro k z
      unfold mainArcReal
      by_cases hz : z ∈ mainFrequency s k
      · rw [indicator_of_mem hz]
        have hab : |z/s k| ≤ 1 := by
          rw [abs_div,abs_of_pos (hs k),div_le_iff₀ (hs k),one_mul,abs_le]
          exact ⟨hz.1.le,hz.2⟩
        have hprod := norm_product_of_quadratic_gap Finset.univ
          (fun i => centeredPhaseMean (ν k i) (z/S k) (c k i))
          (c := a) (x := z/s k) (fun i _ => by
            rw [show z/S k = (z/s k)/L k by simp [S,div_div]]
            exact hNear k i _ hab)
        refine ((Real.norm_eq_abs _).trans_le (Complex.abs_re_le_norm _)).trans (hprod.trans ?_)
        rw [Real.exp_le_exp,card_univ]
        apply (mul_le_mul_iff_right₀ (show 0 < B * (s k)^2 from mul_pos hB (pow_pos (hs k) 2))).mp
        calc
          _ = -(a * z^2) * (B * (Fintype.card (ι k):ℝ)) := by field_simp [(hs k).ne']
          _ ≤ -(a * z^2) * (s k)^2 :=
            mul_le_mul_of_nonpos_left (hsize k) (neg_nonpos.mpr (mul_nonneg ha.le (sq_nonneg _)))
          _ = _ := by field_simp [hB.ne']
      · rw [indicator_of_notMem hz,norm_zero]
        exact (Real.exp_pos _).le
    · intro z
      have hEq : (fun k => (standardizedKernel ν c S k z).re) =ᶠ[atTop]
          (fun k => mainArcReal ν c S s k z) := by
        filter_upwards [hdiv.eventually_ge_atTop (|z|+1)] with k hk
        have H := le_abs_self z
        have H' := neg_abs_le z
        have hz : z ∈ mainFrequency s k := ⟨by linarith, by linarith⟩
        simp only [mainArcReal,indicator_of_mem hz]
      have h := (Complex.continuous_re.tendsto (Real.exp (-(z^2/2)):ℂ)).comp (hLocal z)
      convert h.congr' hEq using 1
      simp only [Complex.ofReal_re]; congr 2; ring
  have hTail : Tendsto (fun k => ∫ z, farArcReal ν c S s k z) atTop (𝓝 0) := by
    apply retained_tail_integral_tendsto _ s g hg hq hq1 hs hlin
    · intro k
      exact ((integrable_indicator_iff (measurableSet_Ioc.diff measurableSet_Ioc)).mpr
        (((hint k).mono_set sdiff_subset).re)).aestronglyMeasurable
    · intro k z
      unfold farArcReal
      by_cases hz : z ∈ fullFrequency S k \ mainFrequency s k
      · rw [indicator_of_mem hz]
        have hab : 1 ≤ |z/s k| := by
          rw [abs_div,abs_of_pos (hs k),le_div_iff₀ (hs k),one_mul]
          by_contra! h
          have hm := abs_lt.mp h
          exact hz.2 (show z ∈ mainFrequency s k from ⟨hm.1,hm.2.le⟩)
        have hu : |z/s k| ≤ Real.pi*L k := by
          rw [abs_div,abs_of_pos (hs k),div_le_iff₀ (hs k)]
          have H : |z| ≤ Real.pi*S k := abs_le.mpr ⟨by linarith only [hz.1.1], hz.1.2⟩
          exact H.trans_eq (by dsimp [S]; ring)
        have hprod := norm_product_of_one_retained_factor Finset.univ (anchor k)
          (Finset.mem_univ _) (fun i => centeredPhaseMean (ν k i) (z/S k) (c k i))
          (q := q) (B := ‖g (z/s k)‖)
          (by
            rw [show z/S k = (z/s k)/L k by simp [S,div_div]]
            exact hRetain k _ hab hu)
          (fun i _ hi => by
            rw [show z/S k = (z/s k)/L k by simp [S,div_div]]
            exact hFar k i _ hi hab hu)
        simp only [card_univ,hcard,Nat.add_sub_cancel] at hprod
        exact ((Real.norm_eq_abs _).trans_le (Complex.abs_re_le_norm _)).trans
          (hprod.trans_eq (mul_comm _ _))
      · rw [indicator_of_notMem hz,norm_zero]
        exact mul_nonneg (pow_nonneg hq _) (norm_nonneg _)
  exact reservoir_scaled_mass_tendsto ν c n S s hmean hS hFreq hint hMain hTail

#print axioms reservoir_scaled_mass_from_split_gap

end KiwiLean.R404
