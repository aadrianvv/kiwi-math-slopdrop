module

public import KiwiLean.P5a.Bernstein
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Simultaneous Bernstein bounds with variable policy costs

The variance peeling is performed separately for each policy, before summing
the error probabilities. A binary code need only be injective. Charging an
extra bit for each data bit lets the sum run over strings of all lengths.
-/

@[expose] public section

namespace KiwiLean.P5a

open MeasureTheory Real

variable {Ω ι : Type*} {M : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ M} {n : ℕ}

/-- A code of length l receives mass 1/(2·4^l). -/
noncomputable def binaryCodeCost (s : List Bool) : ℝ :=
  log (2 * (4 : ℝ) ^ s.length)

private theorem binary_mass :
    let p := fun x : (l : ℕ) × (Fin l → Bool) => 1 / (2 * (4 : ℝ) ^ x.1)
    Summable p ∧ ∑' x, p x = 1 := by
  intro p
  have hf (l : ℕ) : (∑' x : Fin l → Bool, p ⟨l,x⟩) = (1/2 : ℝ)^l / 2 := by
    rw [tsum_fintype]
    simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (4:ℝ) = 2 * 2 by norm_num, mul_pow, div_pow, one_pow]
    field_simp
  have hs : Summable p := by
    refine (summable_sigma_of_nonneg (fun _ => by unfold p; positivity)).mpr
      ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simp_rw [hf]
    exact summable_geometric_two.div_const 2
  refine ⟨hs, ?_⟩
  rw [hs.tsum_sigma]
  simp_rw [hf]
  rw [tsum_div_const, tsum_geometric_two]
  norm_num

theorem binaryCodeCost_mass {code : ι → List Bool} (hi : Function.Injective code) :
    Summable (fun i => exp (-binaryCodeCost (code i))) ∧
      ∑' i, exp (-binaryCodeCost (code i)) ≤ 1 := by
  let e : ι → (l : ℕ) × (Fin l → Bool) := fun i => ⟨(code i).length, (code i).get⟩
  have he : Function.Injective e := by
    intro i j hij
    apply hi
    simpa only [e, List.ofFn_get] using
      congrArg (fun z : (l : ℕ) × (Fin l → Bool) => List.ofFn z.2) hij
  let p := fun x : (l : ℕ) × (Fin l → Bool) => 1 / (2 * (4 : ℝ) ^ x.1)
  obtain ⟨hp, hsum⟩ : Summable p ∧ ∑' x, p x = 1 := binary_mass
  have hw : (fun i => exp (-binaryCodeCost (code i))) = p ∘ e := by
    funext i
    rw [binaryCodeCost, exp_neg, exp_log (by positivity), ← one_div]
    rfl
  change Summable _ ∧ tsum (fun i => exp (-binaryCodeCost (code i))) ≤ 1
  rw [hw]
  refine ⟨hp.comp_injective he, ?_⟩
  exact (Summable.tsum_le_tsum_of_inj e he (fun _ _ => by unfold p; positivity)
    (fun _ => le_rfl) (hp.comp_injective he) hp).trans_eq hsum

private theorem log_half (hn : 2 ≤ n) : 1/2 ≤ log (n : ℝ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h := log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by positivity)
  rw [log_inv] at h
  linarith [log_le_log (by norm_num) hn']

private theorem bernstein_probability (hn : 2 ≤ n) (u : ℝ) :
    (n+1 : ℝ) * (2 * exp (-(u + 13 * log n))) ≤ exp (-u) / (n : ℝ)^10 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have h₁ : 2 * ((n:ℝ)+1) ≤ (n:ℝ)^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sq_nonneg (n : ℝ))]
  have he : exp (13 * log n) = (n:ℝ)^13 := by
    rw [show (13:ℝ) = ↑(13:ℕ) by norm_num, exp_nat_mul, exp_log hn₀]
  rw [neg_add, exp_add, exp_neg (13 * log n), he]
  field_simp
  linarith

private theorem threshold_comparison {v b W U : ℝ} (hb : 0 < b) (hW : 0 ≤ W)
    (hU₀ : 0 ≤ U) (hU : U ≤ 14 * W) :
    2 * √(v * U) + 4 * b * U ≤ 56 * (√(v * W) + b * W) := by
  have hs : √(v * U) ≤ 4 * √(v * W) := by
    by_cases hv : 0 ≤ v
    · have he : v * U ≤ 4 ^ 2 * (v * W) := by
        linarith only [mul_le_mul_of_nonneg_left hU hv, mul_nonneg hv hW]
      refine (sqrt_le_sqrt he).trans_eq ?_
      rw [sqrt_mul (sq_nonneg _), sqrt_sq (by norm_num)]
    · have hv' := le_of_not_ge hv
      rw [sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hv' hU₀)]
      positivity
  linarith only [hs, sqrt_nonneg (v*W), mul_le_mul_of_nonneg_left hU hb.le]

/-- Sum the exceptional probabilities over a countable family. W is the final
budget for the displayed estimate, chosen to dominate the normalized cost. -/
private theorem bernstein_cost_aux [Countable ι] (hn : 2 ≤ n)
    (D : ι → ℕ → Ω → ℝ) (B u W : ι → ℝ)
    (h : ∀ i, BoundedDifferences μ ℱ (D i) n (B i)) (hb : ∀ i, 0 < B i)
    (hs : Summable (fun i => exp (-u i))) (hc : ∑' i, exp (-u i) ≤ 1)
    (hw : ∀ i, u i + 13 * log n ≤ 14 * W i) :
    μ.real {ω | ∃ i, 56 * (√(predictableVariance μ ℱ (D i) n ω * W i) + B i * W i) ≤
      |∑ t ∈ Finset.range n, D i t ω|} ≤ 1 / (n : ℝ)^10 := by
  let E := fun i => {ω | 56 * (√(predictableVariance μ ℱ (D i) n ω * W i) + B i * W i) ≤
      |∑ t ∈ Finset.range n, D i t ω|}
  have hp : ∀ i, μ.real (E i) ≤ exp (-u i) / (n : ℝ)^10 := by
    intro i
    have hu := exp_le_one_iff.mp ((hs.le_tsum i (fun j _ => (exp_pos _).le)).trans hc)
    have hU : 1 ≤ u i + 13 * log n := by linarith [log_half hn]
    have hW : 0 ≤ W i := by linarith [hw i]
    refine le_trans (measureReal_mono ?_ (measure_ne_top μ _))
      (((h i).variance_tail (hb i) hU).trans (bernstein_probability hn (u i)))
    exact fun _ hω => (threshold_comparison (hb i) hW (zero_le_one.trans hU) (hw i)).trans hω
  have hsum : ∑' i, exp (-u i) / (n : ℝ)^10 ≤ 1 / (n : ℝ)^10 := by
    rw [tsum_div_const]
    exact div_le_div_of_nonneg_right hc (by positivity)
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hsum)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hs.div_const _)]
  refine le_trans (measure_mono ?_) ((measure_iUnion_le (μ := μ) E).trans ?_)
  · rintro ω ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  · exact ENNReal.tsum_le_tsum fun i =>
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).mpr (hp i)

/-- Countably many predictable policies with costs whose exponential weights
sum to at most one. This uses the realized variance at each outcome. -/
theorem simultaneous_bernstein_cost [Countable ι] (hn : 2 ≤ n)
    (D : ι → ℕ → Ω → ℝ) (B u : ι → ℝ)
    (h : ∀ i, BoundedDifferences μ ℱ (D i) n (B i)) (hb : ∀ i, 0 < B i)
    (hs : Summable (fun i => exp (-u i))) (hc : ∑' i, exp (-u i) ≤ 1) :
    μ.real {ω | ∃ i, 56 * (√(predictableVariance μ ℱ (D i) n ω * (u i + log n)) +
      B i * (u i + log n)) ≤ |∑ t ∈ Finset.range n, D i t ω|} ≤ 1 / (n : ℝ)^10 := by
  refine bernstein_cost_aux hn D B u (fun i => u i + log n) h hb hs hc ?_
  intro i
  have hu := exp_le_one_iff.mp ((hs.le_tsum i (fun j _ => (exp_pos _).le)).trans hc)
  linarith [log_half hn]

/-- A simultaneous estimate over arbitrary injectively coded policies. There
is no restriction on the number of bits or on the range of the jump bounds. -/
theorem simultaneous_bernstein_code (hn : 2 ≤ n) (code : ι → List Bool)
    (hi : Function.Injective code) (D : ι → ℕ → Ω → ℝ) (B : ι → ℝ)
    (h : ∀ i, BoundedDifferences μ ℱ (D i) n (B i)) (hb : ∀ i, 0 < B i) :
    μ.real {ω | ∃ i, 56 * (√(predictableVariance μ ℱ (D i) n ω * ((code i).length + log n)) +
      B i * ((code i).length + log n)) ≤ |∑ t ∈ Finset.range n, D i t ω|} ≤ 1 / (n : ℝ)^10 := by
  have : Countable ι := hi.countable
  obtain ⟨hs,hc⟩ := binaryCodeCost_mass hi
  refine bernstein_cost_aux hn D B (fun i => binaryCodeCost (code i))
    (fun i => (code i).length + log n) h hb hs hc ?_
  intro i
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold binaryCodeCost
  rw [log_mul (by norm_num) (by positivity), log_pow]
  linarith only [Real.log_le_log (by norm_num) hn',
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4))
      (Nat.cast_nonneg (α := ℝ) (code i).length),
    Nat.cast_nonneg (α := ℝ) (code i).length]

/-- The good event is measurable. Once the policy has been selected, any
pathwise variance bound v may be substituted on that event. -/
theorem bernstein_code_event (hn : 2 ≤ n) (code : ι → List Bool)
    (hi : Function.Injective code) (D : ι → ℕ → Ω → ℝ) (B : ι → ℝ)
    (h : ∀ i, BoundedDifferences μ ℱ (D i) n (B i)) (hb : ∀ i, 0 < B i) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - 1 / (n : ℝ)^10 ≤ μ.real G ∧
      ∀ ω ∈ G, ∀ i, ∀ v : ℝ, predictableVariance μ ℱ (D i) n ω ≤ v →
        |∑ t ∈ Finset.range n, D i t ω| ≤
          56 * (√(v * ((code i).length + log n)) + B i * ((code i).length + log n)) := by
  have : Countable ι := hi.countable
  let W := fun i => (code i).length + log (n : ℝ)
  let F := {ω | ∃ i, 56 * (√(predictableVariance μ ℱ (D i) n ω * W i) + B i * W i) ≤
      |∑ t ∈ Finset.range n, D i t ω|}
  have hm : MeasurableSet F := by
    unfold F
    simp only [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun i => ?_
    have hv : Measurable (predictableVariance μ ℱ (D i) n) := by
      unfold predictableVariance
      refine Finset.measurable_fun_sum _ fun j _ => ?_
      exact stronglyMeasurable_condExp.measurable.mono (ℱ.le j) le_rfl
    have hz : Measurable (fun ω => ∑ j ∈ Finset.range n, D i j ω) :=
      Finset.measurable_fun_sum _ fun j hj =>
        ((h i).adapted j (Finset.mem_range.mp hj)).mono (ℱ.le _) le_rfl
    apply measurableSet_le
    · exact measurable_const.mul ((hv.mul measurable_const).sqrt.add measurable_const)
    · simpa only [Real.norm_eq_abs] using hz.norm
  refine ⟨Fᶜ, hm.compl, ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub hm]
    exact sub_le_sub_left (simultaneous_bernstein_code hn code hi D B h hb) _
  · intro ω hω i v hv
    have hlt : |∑ t ∈ Finset.range n, D i t ω| <
        56 * (√(predictableVariance μ ℱ (D i) n ω * W i) + B i * W i) :=
      lt_of_not_ge fun hbad => hω ⟨i,hbad⟩
    have hw : 0 ≤ W i := add_nonneg (Nat.cast_nonneg _) (by linarith [log_half hn])
    exact hlt.le.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (sqrt_le_sqrt (mul_le_mul_of_nonneg_right hv hw)) _) (by norm_num))

end KiwiLean.P5a
