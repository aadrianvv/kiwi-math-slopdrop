module

public import KiwiLean.P5a.SparseLayer

/-! # Expected variance of a weighted layer against an enclosing block

The reference may be the node itself or its parent. In the first case
the bound keeps the coefficient squared inside the average, so that
the loss controls the cost of changing weights. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open MeasureTheory Finset ClockGrid Real
open scoped BigOperators

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}
    {m j d n : ℕ} {r : ℤ} {c : ℝ} {S : ℕ → ℝ} {z : ℕ → ℤ}

noncomputable def cutStep (μ : Measure Ω) (Y : Ω → ℝ) (S : ℕ → ℝ) (z : ℕ → ℤ)
    (n : ℕ) (r : ℤ) (d : ℕ) (c : ℝ) (B : ClockNode m → ClockNode j) (p : ClockNode m) :=
  maskedNoise μ Y S (block r d (B p)) (canonicalCuts (clock μ Y) S z n r d c m p)
    (canonicalTarget (clock μ Y) S z n r d c m p)

noncomputable def cutValue (μ : Measure Ω) (Y : Ω → ℝ) (S : ℕ → ℝ) (z : ℕ → ℤ)
    (n : ℕ) (r : ℤ) (d : ℕ) (c : ℝ) (B : ClockNode m → ClockNode j) (p : ClockNode m) :=
  cutNoise (blockNoise μ Y S) (canonicalCuts (clock μ Y) S z n r d c)
    (canonicalNoise μ Y S z n r d c) (block r d (B p)) p / width d m

theorem cutStep_sum (hK : ∀ x, 0 ≤ clock μ Y x) (hc : 0 < c) (hC : ∀ x, clock μ Y x ≤ c/2)
    (hz : Monotone z) (hd : m+1 ≤ d) (B : ClockNode (m+1) → ClockNode j)
    (p : ClockNode (m+1)) :
    ∑ t ∈ range n, cutStep μ Y S z n r d c B p t (S (t+1) - S t) =
      width d (m+1) * cutValue μ Y S z n r d c B p := by
  have hr := ((canonicalCuts_control hK hc hC hz S n r d).inside m hd p).trans
    (times_subset _ _ _)
  have hw : 0 < (width d (m+1) : ℝ) := Nat.cast_pos.mpr (width_pos _ _)
  rw [cutValue,mul_div_cancel₀ _ hw.ne']
  simp only [cutStep,maskedNoise,sum_ite_mem,inter_eq_right.mpr hr,cutNoise,
    canonicalNoise,blockNoise_eq_at]

private theorem enclosed_target (p : ClockNode m) (q : ClockNode j)
    (hb : block r d p ⊆ block r d q) (t : ℕ) :
    canonicalTarget (clock μ Y) S z n r d c m p t ∈
      Set.Icc (left r d q : ℝ) (left r d q + (width d j : ℝ)) := by
  have hw := width_pos d m
  have ha := mem_Ico.mp (hb (show left r d p ∈ block r d p from
    mem_Ico.mpr ⟨le_rfl,by omega⟩))
  have he := mem_Ico.mp (hb (show left r d p + width d m - 1 ∈ block r d p from
    mem_Ico.mpr ⟨by omega,by omega⟩))
  have h₁ : (left r d q : ℝ) ≤ left r d p := by exact_mod_cast ha.1
  have h₂ : (left r d p : ℝ) + (width d m : ℝ) ≤ (left r d q : ℝ) + width d j := by
    exact_mod_cast (show left r d p + width d m ≤ left r d q + width d j by omega)
  exact Set.Icc_subset_Icc h₁ h₂ (canonicalTarget_bounds p t)

private theorem cutStep_one [IsProbabilityMeasure μ] (hY : MemLp Y 2 μ)
    (hμ : ∫ ω, Y ω ∂μ = 0) (hpos : ∀ u : ℝ, |u| ≤ 2 → 1 ≤ clock μ Y u)
    (hc : 0 < c) (hC : ∀ x, clock μ Y x ≤ c/2) (hz : Monotone z)
    (hd : m+1 ≤ d) (hj : j ≤ d) (B : ClockNode (m+1) → ClockNode j)
    (p : ClockNode (m+1)) (hb : block r d p ⊆ block r d (B p)) (a : ℝ) :
    frozenVariance μ Y n (fun t y => a * cutStep μ Y S z n r d c B p t y) ≤
      8 * (1 + ∫ ω, Y ω ^ 2 ∂μ) * (width d j : ℝ)^2 *
        (a^2 * density (clock μ Y) S z n r d j (B p)) := by
  let I := canonicalCuts (clock μ Y) S z n r d c (m+1) p
  let T := times z n (block r d (B p))
  let L := fun t => blockClock (clock μ Y) (block r d (B p)) (S t)
  let A := 8 * (1 + ∫ ω, Y ω ^ 2 ∂μ) * width d j
  have hK := clock_nonneg (hY.integrable (by norm_num)) hμ
  have hi : I ⊆ T := by
    intro t ht
    have hh := mem_times.mp ((canonicalCuts_control hK hc hC hz S n r d).inside m hd p ht)
    exact mem_times.mpr ⟨hh.1,hb hh.2⟩
  have ht := times_subset z n (block r d (B p))
  have hy : 0 ≤ ∫ ω, Y ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hA : 0 ≤ A := by unfold A; positivity
  have he (t : ℕ) :
      (∫ ω, (a * cutStep μ Y S z n r d c B p t (Y ω))^2 ∂μ) ≤
        a^2 * A * (if t ∈ T then L t else 0) := by
    simp_rw [mul_pow]
    rw [integral_const_mul,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    by_cases h : t ∈ I
    · have h' : (∫ ω, (interpolatedNoise μ Y (S t)
          (canonicalTarget (clock μ Y) S z n r d c (m+1) p t) (Y ω) -
          blockNoiseAt μ Y (S t) (block r d (B p)) (Y ω))^2 ∂μ) ≤ A * L t :=
        integral_interpolatedNoise_sub_block_sq_le hY hμ hpos (S t)
          (enclosed_target p (B p) hb t) (block_nonempty _ _ _) (subset_refl _)
      change t ∈ canonicalCuts (clock μ Y) S z n r d c (m+1) p at h
      simpa only [cutStep,maskedNoise,ite_eq_left h,ite_eq_left (hi h)] using h'
    · change t ∉ canonicalCuts (clock μ Y) S z n r d c (m+1) p at h
      simp only [cutStep,maskedNoise,ite_eq_right h,zero_pow (by decide : (2:ℕ) ≠ 0),
        integral_zero]
      exact mul_nonneg hA (ite_nonneg (blockClock_nonneg hK _ _) le_rfl)
  unfold frozenVariance
  refine (sum_le_sum (s := range n) fun t _ => he t).trans_eq ?_
  have hw : 0 < (width d j : ℝ) := Nat.cast_pos.mpr (width_pos _ _)
  rw [← mul_sum,sum_ite_mem,inter_eq_right.mpr ht,density_eq hj]
  unfold A L
  field_simp

noncomputable def unitVariance (μ : Measure Ω) (Y : Ω → ℝ) :=
  128 * (1 + ∫ ω, Y ω ^ 2 ∂μ)

theorem unitVariance_pos (μ : Measure Ω) (Y : Ω → ℝ) : 0 < unitVariance μ Y := by
  have hy : 0 ≤ ∫ ω, Y ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  unfold unitVariance
  positivity

theorem cutStep_variance [IsProbabilityMeasure μ] (hY : MemLp Y 2 μ)
    (hμ : ∫ ω, Y ω ∂μ = 0) (hpos : ∀ u : ℝ, |u| ≤ 2 → 1 ≤ clock μ Y u)
    (hc : 0 < c) (hC : ∀ x, clock μ Y x ≤ c/2) (hz : Monotone z)
    (hd : m+1 ≤ d) (hj : j ≤ d) (B : ClockNode (m+1) → ClockNode j)
    (hb : ∀ p, block r d p ⊆ block r d (B p)) (hw : width d j ≤ 2*width d (m+1))
    (a : ClockNode (m+1) → ℝ) :
    let D := density (clock μ Y) S z n r d
    frozenVariance μ Y n (fun t y => ∑ p, a p * cutStep μ Y S z n r d c B p t y) ≤
      width d (m+1) * (2:ℝ)^d * (unitVariance μ Y * (𝔼 p, (a p)^2 * D j (B p))) := by
  intro D
  let F := fun p t y => a p * cutStep μ Y S z n r d c B p t y
  let Q := fun p : ClockNode (m+1) => times z n (block r d p)
  have hK := clock_nonneg (hY.integrable (by norm_num)) hμ
  have hf (p) (_ : p ∈ univ) (t) (ht : t ∉ Q p) (y) : F p t y = 0 := by
    have hh : t ∉ canonicalCuts (clock μ Y) S z n r d c (m+1) p :=
      fun h => ht ((canonicalCuts_control hK hc hC hz S n r d).inside m hd p h)
    simp only [F,cutStep,maskedNoise,ite_eq_right hh,mul_zero]
  have hs := frozen_disjoint μ Y n univ Q F (fun _ => 1)
    (fun _ _ _ _ h => times_disjoint z n hd h) hf (fun _ _ => by norm_num)
  simp only [one_mul] at hs
  refine hs.trans ((mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun p _ =>
    cutStep_one hY hμ hpos hc hC hz hd hj B p (hb p) (a p)) (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
  have hy : 0 ≤ ∫ ω, Y ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hD : 0 ≤ ∑ p, (a p)^2 * D j (B p) :=
    sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (density_nonneg hK _ _)
  have hw' : (width d j : ℝ)^2 ≤ (2*(width d (m+1) : ℝ))^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hw) _
  have h₁ := mul_le_mul_of_nonneg_right hw' (by positivity :
    0 ≤ (1 + ∫ ω, Y ω ^ 2 ∂μ) * ∑ p, (a p)^2 * D j (B p))
  have h₂ : (2:ℝ)^(m+1)*width d (m+1) = (2:ℝ)^d := by exact_mod_cast width_mul hd
  rw [← mul_sum,expect_eq_sum_div_card,card_univ,SparseGrid.card_clockNode,Nat.cast_pow,Nat.cast_ofNat,
    ← h₂, unitVariance]
  have hx : (2:ℝ)^(m+1) ≠ 0 := by positivity
  change 4*(8*(1 + ∫ ω, Y ω ^ 2 ∂μ)*(width d j:ℝ)^2 *
      (∑ p, (a p)^2 * D j (B p))) ≤ _
  rw [show (width d (m+1) : ℝ) * ((2:ℝ)^(m+1) * width d (m+1)) *
        (128 * (1 + ∫ ω, Y ω ^ 2 ∂μ) * ((∑ p, (a p)^2 * D j (B p)) / (2:ℝ)^(m+1))) =
      128 * (width d (m+1) : ℝ)^2 * (1 + ∫ ω, Y ω ^ 2 ∂μ) * (∑ p, (a p)^2 * D j (B p))
    by field_simp]
  linarith only [h₁]

end KiwiLean.P5a.SparseReplay
