import KiwiLean.R552.CompletionRatios

/-!
# Ordinary integer counts for the retained exposure

A residual matching pattern contributes the product of its block
completion counts. This file converts the raw counting inequalities and
a vanishing relative discarded tail at one defect into the normalized
exposure bounds, and concludes the log discrepancy tends to zero.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Nat Topology
namespace KiwiLean.R552.Profile.Completions

variable {q s : ℕ} {α β : Type*} {d : ℕ → ℕ} (C : Completions q s d α β)

def rawRow (n : ℕ) (a : α) (j : Fin q → ℕ) : ℕ :=
  ∑ x ∈ C.states a n, ∏ i, C.count a n x i (j i)

private lemma local_cancel {c : ℕ → ℕ} (hc : 0 < c 0) (d l j : ℕ) :
    ((c 0 : ℝ) * (l ! : ℝ)) * localEntry d l c j = (c j : ℝ) / (d : ℝ)^j := by
  have hc' : (c 0 : ℝ) ≠ 0 := by positivity
  have hl : (l ! : ℝ) ≠ 0 := by positivity
  simp only [localEntry,div_eq_mul_inv]
  calc
    _ = ((c 0 : ℝ) * (c 0 : ℝ)⁻¹) * ((l ! : ℝ) * (l ! : ℝ)⁻¹) *
        ((c j : ℝ) * ((d : ℝ)^j)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hc',mul_inv_cancel₀ hl,one_mul,one_mul]

lemma row_scale (hd : Tendsto d atTop atTop) (n : ℕ) (a : α) (j : Fin q → ℕ) :
    (C.patterns hd).row n a j =
      (C.rawRow n a j : ℝ) / ((d n)! : ℝ)^q / (d n : ℝ)^((C.shape a).shift + ∑ i, j i) := by
  rw [Patterns.row,rawRow,Nat.cast_sum,sum_div,sum_div]
  refine sum_congr rfl fun x hx => ?_
  change C.amplitude a n x * (∏ i, localEntry (d n) ((C.shape a).gap i)
    (C.count a n x i) (j i)) = _
  rw [amplitude,div_mul_eq_mul_div,div_mul_eq_mul_div,← prod_mul_distrib]
  have hi (i : Fin q) := local_cancel (C.saturated a n x hx i) (d n) ((C.shape a).gap i) (j i)
  simp only [hi,prod_div_distrib,prod_pow_eq_pow_sum,Nat.cast_prod,pow_add]
  ring

variable [Fintype α]

def retainedCount (n b : ℕ) : ℕ :=
  ∑ a, if (C.shape a).shift ≤ b then
    ∑ j ∈ piAntidiag univ (b - (C.shape a).shift), C.rawRow n a j else 0

lemma retained_scale (hd : Tendsto d atTop atTop) (n b : ℕ) :
    retainedCoeff (C.patterns hd).shape ((C.patterns hd).row n) b =
      (C.retainedCount n b : ℝ) / ((d n)! : ℝ)^q / (d n : ℝ)^b := by
  rw [retainedCoeff,retainedCount,Nat.cast_sum,sum_div,sum_div]
  refine sum_congr rfl fun a _ => ?_
  change slice (C.shape a) ((C.patterns hd).row n a) b = _
  rw [slice]
  by_cases h : (C.shape a).shift ≤ b
  · rw [ite_eq_left h,ite_eq_left h,Nat.cast_sum,sum_div,sum_div]
    refine sum_congr rfl fun j hj => ?_
    have hj' : ∑ i, j i = b - (C.shape a).shift := (mem_piAntidiag.mp hj).1
    rw [row_scale,hj',Nat.add_sub_of_le h]
  · simp [h]

/-- At each defect the retained integer count is at most the ordinary
coefficient. The discarded part at the target defect is negligible
relative to the corresponding balanced-block count. -/
structure Counts (P : ℕ → ℕ[X]) : Prop where
  lower : ∀ᶠ n in atTop, ∀ b ≤ q*d n, C.retainedCount n b ≤ (P n).coeff (q*d n-b)
  discarded : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    ((P n).coeff (q*d n-s) : ℝ) ≤ C.retainedCount n s +
      ε n * ((blockPolynomial (d n) ^ q).coeff (q*d n-s) : ℝ)

variable {C} {P : ℕ → ℕ[X]} [NeZero q] (hd : Tendsto d atTop atTop)

include hd
theorem Counts.covers (hc : C.Counts P) : (C.patterns hd).Covers d P := by
  have lower : ∀ᶠ n in atTop, ∀ b ≤ q*d n,
      retainedCoeff (C.patterns hd).shape ((C.patterns hd).row n) b ≤
        normalizedCoeff q (d n) b (P n) := by
    filter_upwards [hc.lower] with n hn b hb
    rw [retained_scale,normalizedCoeff]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast hn b hb) (by positivity)) (by positivity)
  refine ⟨lower,?_⟩
  obtain ⟨ε,hε,hE⟩ := hc.discarded
  have hs : ∀ᶠ n in atTop, s ≤ q*d n := by
    filter_upwards [hd.eventually (eventually_ge_atTop s)] with n hn
    exact hn.trans (Nat.le_mul_of_pos_left _ (NeZero.pos q))
  have hl : Tendsto (fun n => ε n * blockMass q (d n) s) atTop (𝓝 0) := by
    simpa only [zero_mul,Function.comp_apply] using hε.mul ((blockMass_limit q s).comp hd)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [lower,hs] with n hn hh
    exact sub_nonneg.mpr (hn s hh)
  · filter_upwards [hE,hs] with n hn hh
    rw [← normalizedCoeff_block q (d n) s hh,retained_scale,normalizedCoeff,normalizedCoeff,
      ← sub_div,← sub_div,← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr hn) (by positivity)) (by positivity)

theorem Counts.discrepancy (hc : C.Counts P)
    (hdeg : ∀ᶠ n in atTop, (P n).natDegree ≤ q*d n)
    (he : ∀ᶠ n in atTop, ∀ x : ℝ, 0 < x → value (P n) x ≤ value (blockPolynomial (d n) ^ q) x)
    (hv : ∀ᶠ n in atTop, (blockPolynomial (d n) ^ q).coeff (q*d n-s) ≤ (P n).coeff (q*d n-s)) :
    Tendsto (fun n => Real.log (value (blockPolynomial (d n) ^ q) (q * (d n : ℝ))) -
      Real.log (value (P n) (q * (d n : ℝ)))) atTop (𝓝 0) :=
  (hc.covers hd).discrepancy hd hdeg he hv

#print axioms Counts.discrepancy
end KiwiLean.R552.Profile.Completions
