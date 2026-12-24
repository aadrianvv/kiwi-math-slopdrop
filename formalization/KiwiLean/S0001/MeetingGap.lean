import KiwiLean.S0001.MeetingSemigroup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Algebra.Order.Star.Real

open scoped BigOperators Matrix
open Matrix MeasureTheory Set Filter

namespace KiwiLean.S0001

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonalization also provides the spectral gap directly from the
    trace of the inverse. -/
theorem spectral_gap_from_trace (S : Matrix ι ι ℝ) (hS : S.PosDef)
    (H : ℝ) (hH : 0 < H) (htrace : trace S⁻¹ ≤ H) :
    (S - (1/H) • (1 : Matrix ι ι ℝ)).PosSemidef := by
  let U := star hS.1.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
  let s := hS.1.eigenvalues
  have hFs : F S = diagonal s := by
    change Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) (star hS.1.eigenvectorUnitary) S = _
    simpa using hS.1.conjStarAlgAut_star_eigenvectorUnitary
  have htr : ∀ A : Matrix ι ι ℝ, trace (F A) = trace A := by
    intro A
    change trace ((U : Matrix ι ι ℝ) * A * star (U : Matrix ι ι ℝ)) = _
    rw [trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  have hSinv : F S⁻¹ = (F S)⁻¹ := by
    have hinv := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
    have hprod := congrArg (fun A : Matrix ι ι ℝ => F A) hinv
    rw [map_mul, map_one] at hprod
    exact (Matrix.inv_eq_right_inv hprod).symm
  have hdiagInv : (diagonal s : Matrix ι ι ℝ)⁻¹ = diagonal (fun i => (s i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp
      exact mul_inv_cancel₀ (show s i ≠ 0 from ne_of_gt (hS.eigenvalues_pos i))
    · simp [hij]
  rw [hFs, hdiagInv] at hSinv
  have hsum : (∑ i, 1 / s i) = trace S⁻¹ := by
    rw [← htr S⁻¹, hSinv, Matrix.trace_diagonal]
    simp [one_div]
  have hs : ∀ i, 0 < s i := fun i => hS.eigenvalues_pos i
  have hgap : ∀ i, 1/H ≤ s i := by
    intro i
    have hi : 1 / s i ≤ ∑ j, 1 / s j :=
      Finset.single_le_sum (f := fun j => 1/s j) (fun j _ => div_nonneg zero_le_one (hs j).le) (Finset.mem_univ i)
    rw [hsum] at hi
    have hHs := (div_le_iff₀ (hs i)).1 (hi.trans htrace)
    apply (div_le_iff₀ hH).2
    rwa [mul_comm]
  let A := S - (1/H) • (1 : Matrix ι ι ℝ)
  have hFA : F A = diagonal (fun i => s i - 1/H) := by
    dsimp [A]
    rw [map_sub, map_smul, map_one, hFs]
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [hij]
  have hFApos : (F A).PosSemidef := by
    rw [hFA, posSemidef_diagonal_iff]
    exact fun i => sub_nonneg.mpr (hgap i)
  change ((U : Matrix ι ι ℝ) * A * star (U : Matrix ι ι ℝ)).PosSemidef at hFApos
  exact (Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff).mp hFApos

/-- Nonnegative trace of `Pᵀ (S-λI) P` implies the matrix energy lower bound. -/
theorem trace_gram_energy_ge (S P : Matrix ι ι ℝ) (lam : ℝ)
    (hgap : (S - lam • (1 : Matrix ι ι ℝ)).PosSemidef) :
    lam * trace (P * Pᵀ) ≤ trace (S * (P * Pᵀ)) := by
  have h := (hgap.conjTranspose_mul_mul_same P).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, ← trace_mul_cycle (S - lam • 1) P Pᵀ, Matrix.mul_assoc, sub_mul, smul_mul_assoc, one_mul, trace_sub, trace_smul] at h
  exact sub_nonneg.mp h

/-- The actual matrix heat trace is the sum of squares of all entries. -/
theorem heatGram_trace_eq_sum_sq (D : Matrix ι ι ℝ) (t : ℝ) :
    trace (heatGram D t) = ∑ i, ∑ j, (heat D t i j)^2 := by
  rw [heatGram, heat_transpose]
  unfold trace
  apply Finset.sum_congr rfl
  intro i hi
  change (heat D t * (heat D t)ᵀ) i i = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]

/-- Entrywise Gram bound by the nonnegative trace. -/
theorem heatGram_entry_abs_le_trace (D : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    |heatGram D t i j| ≤ trace (heatGram D t) := by
  rw [heatGram_trace_eq_sum_sq, heatGram, heat_transpose, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  let P := heat D t
  have hle : ∀ k, |P i k * P j k| ≤ ((P i k)^2 + (P j k)^2)/2 := by
    intro k
    rw [abs_mul]
    nlinarith [sq_nonneg (|P i k|-|P j k|), sq_abs (P i k), sq_abs (P j k)]
  have hsum : ∑ k, |P i k * P j k| ≤ (∑ k, (P i k)^2 + ∑ k, (P j k)^2)/2 := by
    calc
      _ ≤ ∑ k, (((P i k)^2 + (P j k)^2)/2) := Finset.sum_le_sum fun k _ => hle k
      _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hrow : ∀ a, ∑ k, (P a k)^2 ≤ ∑ l, ∑ k, (P l k)^2 := fun a =>
    Finset.single_le_sum (f := fun l => ∑ k, (P l k)^2)
      (fun l _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ a)
  have hab : |∑ k, P i k * P j k| ≤ ∑ k, |P i k * P j k| := Finset.abs_sum_le_sum_abs _ _
  change |∑ k, P i k * P j k| ≤ ∑ l, ∑ k, (P l k)^2
  linarith [hrow i, hrow j]

/-- The actual exponential Gram trace decays at the spectral-gap rate. -/
theorem heatGram_trace_decay (S D : Matrix ι ι ℝ) (H : ℝ)
    (hH : 0 < H) (hD : D + Dᵀ = S + S)
    (hgap : (S - (1/H) • (1 : Matrix ι ι ℝ)).PosSemidef)
    (t : ℝ) (ht : 0 ≤ t) :
    trace (heatGram D t) ≤ (Fintype.card ι : ℝ) * Real.exp (-2*t/H) := by
  let w : ℝ → ℝ := fun u => trace (heatGram D u)
  let d : ℝ → ℝ := fun u => -2 * trace (S * heatGram D u)
  have hder : ∀ u ∈ Icc 0 t, HasDerivAt w (d u) u :=
    fun u _ => heatGram_trace_deriv S D hD u
  have hh : ∀ u ∈ Icc 0 t, d u ≤ -2 * w u / H := by
    intro u hu
    have h := trace_gram_energy_ge S (heat D u) (1/H) hgap
    rw [← heat_transpose, ← heatGram] at h
    dsimp [d,w]
    have hr : -2 * trace (heatGram D u) / H = -2 * (1/H * trace (heatGram D u)) := by ring
    rw [hr]
    linarith
  have h := gap_decay H 0 t w d hH ht hder hh
  dsimp [w] at h
  rwa [heatGram_zero, trace_one, sub_zero] at h

/-- Entrywise convergence at infinity and integrability of the Gram matrix,
    deduced from the spectral gap. -/
theorem heatGram_decay_integrable (S D : Matrix ι ι ℝ) (H : ℝ)
    (hH : 0 < H) (hD : D + Dᵀ = S + S)
    (hgap : (S - (1/H) • (1 : Matrix ι ι ℝ)).PosSemidef) :
    (∀ i j, IntegrableOn (fun t => heatGram D t i j) (Ioi (0 : ℝ))) ∧
    (∀ i j, Tendsto (fun t => heatGram D t i j) atTop (nhds 0)) := by
  have hbound : ∀ i j t, 0 ≤ t → |heatGram D t i j| ≤
      (Fintype.card ι : ℝ) * Real.exp ((-2/H)*t) := by
    intro i j t ht
    have h := (heatGram_entry_abs_le_trace D t i j).trans (heatGram_trace_decay S D H hH hD hgap t ht)
    convert h using 3; ring
  have hcoef : -2/H < 0 := div_neg_of_neg_of_pos (by norm_num) hH
  constructor
  · intro i j
    have hI : IntegrableOn (fun t => (Fintype.card ι : ℝ) * Real.exp ((-2/H)*t)) (Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi hcoef 0).const_mul _
    apply Integrable.mono' hI
    · exact (continuous_iff_continuousAt.mpr fun t => (heatGram_entry_deriv D i j t).continuousAt).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hbound i j t ht.le
  · intro i j
    apply squeeze_zero_norm' (f := fun t => heatGram D t i j)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hbound i j t ht
    · have hlim : Tendsto (fun t : ℝ => (-2/H)*t) atTop atBot := (tendsto_const_mul_atBot_of_neg hcoef).2 tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hlim).const_mul (Fintype.card ι : ℝ)

/-- Unconditional finite-dimensional nonreversible Hilbert--Schmidt theorem
    for a generator with positive definite symmetric part; no decay or
    integrability assumption is needed. -/
theorem heatGram_trace_integral_le_of_posDef (S D : Matrix ι ι ℝ) (hS : S.PosDef)
    (hD : D + Dᵀ = S + S) (H : ℝ) (hH : 0 < H) (htrace : trace S⁻¹ ≤ H) :
    (∫ t in Ioi (0 : ℝ), trace (heatGram D t)) ≤ trace S⁻¹ / 2 := by
  obtain ⟨hint,hlim⟩ := heatGram_decay_integrable S D H hH hD (spectral_gap_from_trace S hS H hH htrace)
  exact heatGram_trace_integral_le S D hS hD hint hlim

end KiwiLean.S0001
