import KiwiLean.R404.TriangularVolumeFactorialMoment
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! R404 §8, (17): aggregate the actual local patch budgets. Patches
may overlap. The exterior count uses all O(k) patches; each hidden
reservoir uses at most a fixed number of them. -/

noncomputable section

open Set Filter MeasureTheory Finset
open scoped ENNReal Classical Topology BigOperators

namespace KiwiLean.R404.Triangular

private theorem fourth_le_of_finite_cover {ι : Type*} (s : Finset ι) (V : ι → ℝ)
    {x : ℝ} (hx : 0 ≤ x) (hV : ∀ i, 0 ≤ V i) (h : x ≤ ∑ i ∈ s, V i) :
    x^4 ≤ (s.card:ℝ)^4 * ∑ i ∈ s, (V i)^4 := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · have H : x = 0 := le_antisymm (by simpa only [Finset.sum_empty] using h) hx
    simp [H]
  obtain ⟨i,hi,hle⟩ := s.exists_max_image V hs
  have H : x ≤ (s.card:ℝ)*V i := h.trans (by
    calc
      _ ≤ ∑ _j ∈ s, V i := Finset.sum_le_sum hle
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul])
  calc
    _ ≤ ((s.card:ℝ)*V i)^4 := pow_le_pow_left₀ hx H _
    _ = (s.card:ℝ)^4*(V i)^4 := mul_pow .. 
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => (V j)^4) (fun j _ => pow_nonneg (hV j) _) hi)
      (by positivity)

section
variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Abstract cover arithmetic with normalized patch counts. No
independence of different patch observables is used here. -/
theorem reservoir_patch_budget_normalized
    (patch : κ → Ω → ℝ) (W : Ω → ℝ) (X : ι → Ω → ℝ)
    (cover : ι → Finset κ) {m k b : ℕ} (hm : ∀ i, (cover i).card ≤ m)
    (hi : Fintype.card ι ≤ k) (hk : Fintype.card κ ≤ b*k)
    {C : ℝ} (hC : 0 ≤ C)
    (hPatch0 : ∀ j ω, 0 ≤ patch j ω) (hX0 : ∀ i ω, 0 ≤ X i ω)
    (hWI : Integrable W μ) (hXI : ∀ i, Integrable (fun ω => X i ω ^ 4) μ)
    (hPatchI : ∀ j, Integrable (fun ω => patch j ω ^ 4) μ)
    (hMoment : ∀ j, (∫ ω, patch j ω ^ 4 ∂μ) ≤ C)
    (hWCover : ∀ᵐ ω ∂μ, W ω ≤ ∑ j, patch j ω)
    (hXCover : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ ∑ j ∈ cover i, patch j ω) :
    (∫ ω, W ω ∂μ) + (∑ i, ∫ ω, X i ω ^ 4 ∂μ) ≤
      ((b:ℝ)*(1+C)+(m:ℝ)^5*C)*(k:ℝ) := by
  have elementary (x : ℝ) (hx : 0 ≤ x) : x ≤ 1+x^4 := by
    by_cases h : x ≤ 1
    · exact h.trans (le_add_of_nonneg_right (pow_nonneg hx _))
    · have h' : x ≤ x^4 := by
        simpa only [pow_one] using (pow_le_pow_right₀ (le_of_not_ge h) (by decide : 1 ≤ 4))
      linarith only [h']
  have Wbd : (∫ ω, W ω ∂μ) ≤ (b:ℝ)*(k:ℝ)*(1+C) := by
    calc
      _ ≤ ∫ ω, ∑ j, (1+patch j ω ^ 4) ∂μ :=
        integral_mono_ae hWI (integrable_finsetSum _ (fun j _ => (integrable_const 1).add (hPatchI j)))
          (hWCover.mono fun ω h => h.trans (Finset.sum_le_sum fun j _ => elementary _ (hPatch0 j ω)))
      _ = ∑ j, (1+∫ ω, patch j ω ^ 4 ∂μ) := by
        have H (j : κ) : Integrable (fun ω => 1+patch j ω ^ 4) μ :=
          (integrable_const 1).add (hPatchI j)
        rw [integral_finsetSum _ (fun j _ => H j)]
        exact Finset.sum_congr rfl fun j _ => by
          rw [integral_add (integrable_const 1) (hPatchI j),integral_const,probReal_univ,smul_eq_mul,one_mul]
      _ ≤ ∑ _j : κ, (1+C) := Finset.sum_le_sum fun j _ => add_le_add le_rfl (hMoment j)
      _ = (Fintype.card κ:ℝ)*(1+C) := by simp [mul_add]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
  have Xm (i : ι) : (∫ ω, X i ω ^ 4 ∂μ) ≤ (m:ℝ)^5*C := by
    have HI : Integrable (fun ω => ((cover i).card:ℝ)^4 * ∑ j ∈ cover i, patch j ω ^ 4) μ :=
      (integrable_finsetSum _ (fun j _ => hPatchI j)).const_mul _
    calc
      _ ≤ ∫ ω, ((cover i).card:ℝ)^4 * ∑ j ∈ cover i, patch j ω ^ 4 ∂μ :=
        integral_mono_ae (hXI i) HI ((hXCover i).mono fun ω h =>
          fourth_le_of_finite_cover (cover i) (fun j => patch j ω) (hX0 i ω) (fun j => hPatch0 j ω) h)
      _ = ((cover i).card:ℝ)^4 * ∑ j ∈ cover i, ∫ ω, patch j ω ^ 4 ∂μ := by
        rw [integral_const_mul,integral_finsetSum _ (fun j _ => hPatchI j)]
      _ ≤ ((cover i).card:ℝ)^4 * ∑ _j ∈ cover i, C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hMoment j) (by positivity)
      _ = ((cover i).card:ℝ)^5*C := by
        rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,← pow_succ]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm i) _) hC
  have Xbd : (∑ i, ∫ ω, X i ω ^ 4 ∂μ) ≤ (k:ℝ)*((m:ℝ)^5*C) := by
    calc
      _ ≤ ∑ _i : ι, (m:ℝ)^5*C := Finset.sum_le_sum fun i _ => Xm i
      _ = (Fintype.card ι:ℝ)*((m:ℝ)^5*C) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
  exact (add_le_add Wbd Xbd).trans_eq (by ring)

/-- Eq. (17) from the conditional per-patch fourth moments and
the deterministic covers of the exterior and reservoir counts.
Here L is the mass scale l^d. -/
theorem reservoir_patch_budget
    (patch : κ → Ω → ℝ) (W : Ω → ℝ) (X : ι → Ω → ℝ)
    (cover : ι → Finset κ) {m k b : ℕ} (hm : ∀ i, (cover i).card ≤ m)
    (hi : Fintype.card ι ≤ k) (hk : Fintype.card κ ≤ b*k)
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 < L)
    (hPatch0 : ∀ j ω, 0 ≤ patch j ω) (hX0 : ∀ i ω, 0 ≤ X i ω)
    (hWI : Integrable W μ) (hXI : ∀ i, Integrable (fun ω => X i ω ^ 4) μ)
    (hPatchI : ∀ j, Integrable (fun ω => patch j ω ^ 4) μ)
    (hMoment : ∀ j, (∫ ω, patch j ω ^ 4 ∂μ) ≤ C*L^4)
    (hWCover : ∀ᵐ ω ∂μ, W ω ≤ ∑ j, patch j ω)
    (hXCover : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ ∑ j ∈ cover i, patch j ω) :
    (∫ ω, W ω/L ∂μ) + (∑ i, ∫ ω, (X i ω/L)^4 ∂μ) ≤
      ((b:ℝ)*(1+C)+(m:ℝ)^5*C)*(k:ℝ) := by
  refine reservoir_patch_budget_normalized μ (fun j ω => patch j ω/L)
    (fun ω => W ω/L) (fun i ω => X i ω/L) cover hm hi hk hC
    (fun j ω => div_nonneg (hPatch0 j ω) hL.le)
    (fun i ω => div_nonneg (hX0 i ω) hL.le) (hWI.div_const L) ?_ ?_ ?_ ?_ ?_
  · intro i
    simpa only [div_pow] using (hXI i).div_const (L^4)
  · intro j
    simpa only [div_pow] using (hPatchI j).div_const (L^4)
  · intro j
    simp_rw [div_pow]
    rw [integral_div]
    exact (div_le_iff₀ (pow_pos hL _)).mpr (hMoment j)
  · filter_upwards [hWCover] with ω h
    simpa only [Finset.sum_div] using div_le_div_of_nonneg_right h hL.le
  · intro i
    filter_upwards [hXCover i] with ω h
    simpa only [Finset.sum_div] using div_le_div_of_nonneg_right h hL.le

end

#print axioms reservoir_patch_budget

end KiwiLean.R404.Triangular

