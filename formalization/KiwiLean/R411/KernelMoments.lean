import KiwiLean.R411.KernelAddition

/-! # Finite first moments from the addition formula

Differentiate the separated formula for `G(x+y)` in its first variable.
This proves integrability on the positive quadrant for each translated
derivative. After the shear `(t,y) ↦ (t-y,y)`, integration over `0 < y < t`
introduces the factor `t` required for the first moment.
-/

namespace KiwiLean.R411.FundamentalSolution

open MeasureTheory Set Filter
open scoped Topology

variable {n : ℕ} {g : ℕ → ℝ → ℝ}

/-- The companion matrix applied repeatedly to the low derivatives. -/
private noncomputable def shifted (n : ℕ) (g : ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0 => g
  | j+1 => fun k x => if k+1 < n then shifted n g j (k+1) x
      else -(∑ i ∈ Finset.range n, coeff n i * shifted n g j i x)

private theorem shifted_integrable (hg : FundamentalSolution n g)
    (j k : ℕ) (hk : k < n) :
    IntegrableOn (shifted n g j k) (Ioi 0) := by
  induction j generalizing k with
  | zero => exact hg.integrable k hk.le
  | succ j ih =>
    by_cases h : k+1 < n
    · simpa only [shifted, ite_eq_left h] using ih _ h
    · simp only [shifted, ite_eq_right h]
      exact (integrable_finsetSum (f := fun i x => coeff n i * shifted n g j i x)
        (Finset.range n) (fun i hi =>
          (ih i (Finset.mem_range.mp hi)).const_mul _)).neg

private theorem shifted_deriv (hg : FundamentalSolution n g)
    (j k : ℕ) (hk : k < n) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (shifted n g j k) (shifted n g (j+1) k x) x := by
  induction j generalizing k with
  | zero =>
    simp only [shifted]
    split_ifs with h
    · exact hg.step k hk x hx
    · rw [← hg.top_eq hx, ← show k+1 = n by omega]
      exact hg.step k hk x hx
  | succ j ih =>
    by_cases h : k+1 < n
    · simpa only [shifted, ite_eq_left h] using ih _ h
    · have hd := HasDerivAt.fun_sum (u := Finset.range n)
        (A := fun i y => coeff n i * shifted n g j i y)
        (A' := fun i => coeff n i * shifted n g (j+1) i x)
        (fun i hi => (ih i (Finset.mem_range.mp hi)).const_mul _)
      simpa only [shifted, ite_eq_right h, Pi.neg_def] using hd.neg

private theorem addition_derivative (hg : FundamentalSolution n g)
    (j : ℕ) (hj : j ≤ n) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    g j (x+y) = pairing n (shifted n g j) g x y := by
  induction j generalizing x with
  | zero => exact hg.addition hx hy
  | succ j ih =>
    have hd : HasDerivAt (fun u => g j (u+y)) (g (j+1) (x+y)) x := by
      simpa only [Function.comp_def, mul_one] using
        (hg.step j hj (x+y) (add_pos hx hy)).comp x ((hasDerivAt_id' x).add_const y)
    apply hd.unique
    have hp : HasDerivAt (fun u => pairing n (shifted n g j) g u y)
        (pairing n (shifted n g (j+1)) g x y) x := by
      refine HasDerivAt.fun_sum
        (A := fun i u => coeff n (i+1) *
          ∑ k ∈ Finset.range (i+1), shifted n g j k u * g (i-k) y)
        (A' := fun i => coeff n (i+1) *
          ∑ k ∈ Finset.range (i+1), shifted n g (j+1) k x * g (i-k) y) ?_
      intro i hi
      have := Finset.mem_range.mp hi
      apply HasDerivAt.const_mul
      refine HasDerivAt.fun_sum (A := fun k u => shifted n g j k u * g (i-k) y)
        (A' := fun k => shifted n g (j+1) k x * g (i-k) y) ?_
      intro k hk
      have := Finset.mem_range.mp hk
      exact (hg.shifted_deriv j k (by omega) hx).mul_const _
    apply hp.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with u hu
    exact ih (by omega) hu

/-- All translated derivatives through the order of the equation are
integrable in the two independent nonnegative variables. -/
theorem translated_integrable (hg : FundamentalSolution n g)
    (j : ℕ) (hj : j ≤ n) :
    Integrable (fun p : ℝ × ℝ =>
      (Ioo 0 p.1).indicator (fun _ => g j p.1) p.2) (volume.prod volume) := by
  let f := fun k => (Ioi 0).indicator (shifted n g j k)
  let h := fun k => (Ioi 0).indicator (g k)
  have hi : Integrable (fun p : ℝ × ℝ => pairing n f h p.1 p.2)
      (volume.prod volume) := by
    unfold pairing
    apply integrable_finsetSum
    intro i hi
    have := Finset.mem_range.mp hi
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro k hk
    have := Finset.mem_range.mp hk
    have hf : Integrable (f k) := (integrable_indicator_iff measurableSet_Ioi).mpr
      (hg.shifted_integrable j k (by omega))
    have hh : Integrable (h (i-k)) := (integrable_indicator_iff measurableSet_Ioi).mpr
      (hg.integrable (i-k) (by omega))
    exact hf.mul_prod hh
  have hp := ((measurePreserving_sub_prod volume volume).integrable_comp
    hi.aestronglyMeasurable).mpr hi
  apply hp.congr
  filter_upwards with p
  change pairing n f h (p.1-p.2) p.2 = _
  by_cases hy : 0 < p.2
  · by_cases hx : p.2 < p.1
    · rw [indicator_of_mem (show p.2 ∈ Ioo 0 p.1 from ⟨hy, hx⟩)]
      have he := hg.addition_derivative j hj (sub_pos.mpr hx) hy
      rw [sub_add_cancel] at he
      simp only [he, pairing, f, h, indicator_of_mem (mem_Ioi.mpr hy),
        indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr hx))]
    · simp [pairing, f, hx, sub_pos]
  · simp [pairing, h, hy]

/-- First moments require no stronger decay hypothesis than integrability. -/
theorem moment (hg : FundamentalSolution n g) (j : ℕ) (hj : j ≤ n) :
    IntegrableOn (fun y => y * g j y) (Ioi 0) := by
  apply (hg.translated_integrable j hj).integral_prod_left.integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo,
    sub_zero, max_eq_left (le_of_lt ht), smul_eq_mul]

/-- The normalized initial-value problem alone suffices to obtain the
entire signed family, including all its Laplace identities. -/
theorem modes (hg : FundamentalSolution n g) :
    ∃ h, h 0 = -g n ∧ SignedModes n h :=
  hg.exists_signedModes fun j hj => hg.moment j hj.le

/-- The integral lower bound of the first test with no additional
moment, high derivative, or transform assumptions. -/
theorem first_test_bound (hg : FundamentalSolution n g) :
    ∃ h, h 0 = -g n ∧ SignedModes n h ∧ ∀ i : ℕ, i+2 < n →
      let R := coeff n i / coeff n (i+1)
      let S := coeff n (i+1) / coeff n (i+2)
      ∃ z ∈ Ioo (1 / (2*R)) (2/R),
        1.44 * (1 / (1 + S / (2*R)) - 1/3) ≤
          2 * |∫ y in Ioi (0 : ℝ), z*y*Real.exp (-z*y) * h (i+1) y| / coeff n (i+1) := by
  exact hg.first_test fun j hj => hg.moment j hj.le

#print axioms moment
#print axioms modes
#print axioms first_test_bound

end KiwiLean.R411.FundamentalSolution
