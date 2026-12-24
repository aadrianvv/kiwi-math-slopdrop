import KiwiLean.S0001.CutHeatConj
import KiwiLean.S0001.UniformizedSemigroup
import KiwiLean.S0001.PoissonBlock
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The physical heat is a genuine stochastic matrix with the checked
invariant mass. This is obtained from the matrix Poisson expansion and finite
powers, not presumed as a semigroup property. -/
open scoped BigOperators Matrix Matrix.Norms.Operator NNReal Topology
open Matrix NormedSpace Finset
noncomputable section
namespace KiwiLean.S0001.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma uniformization_exists_rate (a : V → V → ℝ) (w : V → ℝ)
    (ha : ∀ x z, 0 ≤ a x z) (hw : ∀ x, 0 < w x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, ∑ z, a x z ≤ r * w x := by
  let r := 1 + ∑ x, (∑ z, a x z) / w x
  have hn : ∀ x, 0 ≤ (∑ z, a x z) / w x :=
    fun x ↦ div_nonneg (Finset.sum_nonneg fun z _ ↦ ha x z) (hw x).le
  have hr : 0 < r := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun x _ ↦ hn x)
  refine ⟨r, hr, fun x ↦ (div_le_iff₀ (hw x)).1 ?_⟩
  have he : (∑ z, a x z) / w x ≤ ∑ y, (∑ z, a y z) / w y :=
    Finset.single_le_sum (fun y _ ↦ hn y) (mem_univ x)
  dsimp [r]
  linarith

lemma uniformization_stationary (a : V → V → ℝ) (w : V → ℝ) (r : ℝ)
    (hw : ∀ x, 0 < w x) (hr : 0 < r) (hb : balanced a) (z : V) :
    ∑ x, w x * Uniformization.transition a w r x z = w z := by
  unfold Uniformization.transition
  simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  have hfirst : (∑ x, w x * (a x z / (r * w x))) = (∑ x, a x z) / r := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by
      field_simp [ne_of_gt hr, ne_of_gt (hw x)]
  rw [hfirst, ← hb z]
  simp
  field_simp [ne_of_gt hr, ne_of_gt (hw z)]
  ring

lemma stochastic_powers (P : Matrix V V ℝ) (w : V → ℝ)
    (hp : ∀ x z, 0 ≤ P x z) (hrow : ∀ x, ∑ z, P x z = 1)
    (hw : ∀ z, ∑ x, w x * P x z = w z) :
    ∀ n : ℕ, (∀ x z, 0 ≤ (P^n) x z) ∧ (∀ x, ∑ z, (P^n) x z = 1) ∧
      (∀ z, ∑ x, w x * (P^n) x z = w z) := by
  intro n
  induction n with
  | zero =>
    simp only [pow_zero]
    refine ⟨fun x z ↦ ?_, fun x ↦ ?_, fun z ↦ ?_⟩
    · by_cases hx : x = z <;> simp [Matrix.one_apply, hx]
    · simp [Matrix.one_apply]
    · simp [Matrix.one_apply, mul_ite]
  | succ n ih =>
    rw [pow_succ]
    refine ⟨fun x z ↦ ?_, fun x ↦ ?_, fun z ↦ ?_⟩
    · rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (ih.1 x y) (hp y z)
    · simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hrow, mul_one]
      exact ih.2.1 x
    · simp_rw [Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, ih.2.2]
      exact hw z

def entryEval (x z : V) : Matrix V V ℝ →ₗ[ℝ] ℝ where
  toFun M := M x z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rowEval (x : V) : Matrix V V ℝ →ₗ[ℝ] ℝ where
  toFun M := ∑ z, M x z
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c M := by simp [← Finset.mul_sum]

def columnEval (w : V → ℝ) (z : V) : Matrix V V ℝ →ₗ[ℝ] ℝ where
  toFun M := ∑ x, w x * M x z
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Poissonizing any checked stationary stochastic matrix preserves
    nonnegative entries, row sums and the invariant mass. -/
theorem poisson_heat_stochastic (P : Matrix V V ℝ) (w : V → ℝ)
    (hp : ∀ x z, 0 ≤ P x z) (hrow : ∀ x, ∑ z, P x z = 1)
    (hw : ∀ z, ∑ x, w x * P x z = w z) (lam : ℝ≥0) :
    let T := NormedSpace.exp ((lam : ℝ) • (P - 1))
    (∀ x z, 0 ≤ T x z) ∧ (∀ x, ∑ z, T x z = 1) ∧ (∀ z, ∑ x, w x * T x z = w z) := by
  let T := NormedSpace.exp ((lam : ℝ) • (P - 1))
  have hs := UniformizedSemigroup.exp_poisson P (lam : ℝ)
  have hpow := stochastic_powers P w hp hrow hw
  refine ⟨fun x z ↦ ?_, fun x ↦ ?_, fun z ↦ ?_⟩
  · let L := (entryEval x z).toContinuousLinearMap
    have hh := L.hasSum hs
    have he : HasSum (fun n ↦ PoissonBlock.weight lam n * (P^n) x z) (T x z) := by
      convert hh using 1
      · funext n
        rfl
      · rfl
    change 0 ≤ T x z
    rw [← he.tsum_eq]
    exact tsum_nonneg fun n ↦ mul_nonneg (PoissonBlock.weight_nonneg lam n) ((hpow n).1 x z)
  · let L := (rowEval x).toContinuousLinearMap
    have hh := L.hasSum hs
    have he : HasSum (fun n ↦ PoissonBlock.weight lam n) (∑ z, T x z) := by
      convert hh using 1
      · funext n
        change PoissonBlock.weight lam n = ∑ z, PoissonBlock.weight lam n * (P^n) x z
        rw [← Finset.mul_sum, (hpow n).2.1 x, mul_one]
      · rfl
    exact he.unique (PoissonBlock.weight_hasSum lam)
  · let L := (columnEval w z).toContinuousLinearMap
    have hh := L.hasSum hs
    have he : HasSum (fun n ↦ PoissonBlock.weight lam n * w z) (∑ x, w x * T x z) := by
      convert hh using 1
      · funext n
        change PoissonBlock.weight lam n * w z = ∑ x, w x * (PoissonBlock.weight lam n * (P^n) x z)
        have he1 : (∑ x, w x * (PoissonBlock.weight lam n * (P^n) x z)) =
            PoissonBlock.weight lam n * ∑ x, w x * (P^n) x z := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
        rw [he1, (hpow n).2.2 z]
      · rfl
    exact he.unique (by simpa using (PoissonBlock.weight_hasSum lam).mul_right (w z))

/-- The nonreversible stationary-mass Laplacian exponential is a genuine
    stationary stochastic matrix for all t≥0. -/
theorem physical_heat_stochastic (w : V → ℝ) (a : V → V → ℝ)
    (hw : ∀ x, 0 < w x) (ha : ∀ x z, 0 ≤ a x z) (hb : balanced a)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ x z, 0 ≤ heat (rateLap w a) t x z) ∧
    (∀ x, ∑ z, heat (rateLap w a) t x z = 1) ∧
    (∀ z, ∑ x, w x * heat (rateLap w a) t x z = w z) := by
  obtain ⟨r, hr, hcap⟩ := uniformization_exists_rate a w ha hw
  rw [heat_uniformized w a hw r hr t]
  let P : Matrix V V ℝ := Matrix.of (Uniformization.transition a w r)
  let lam : ℝ≥0 := ⟨r*t, mul_nonneg hr.le ht⟩
  exact poisson_heat_stochastic P w
    (Uniformization.transition_nonnegative a w r ha hw hr hcap)
    (Uniformization.transition_row_sum a w r)
    (uniformization_stationary a w r hw hr hb) lam

lemma heatDensity_nonneg_mass (w : V → ℝ) (a : V → V → ℝ)
    (hw : ∀ x, 0 < w x) (ha : ∀ x z, 0 ≤ a x z) (hb : balanced a)
    (t : ℝ) (ht : 0 ≤ t) (i : V) :
    (∀ z, 0 ≤ heatDensity w a i t z) ∧ (∑ z, w z * heatDensity w a i t z = 1) := by
  obtain ⟨h0, hrow, _⟩ := physical_heat_stochastic w a hw ha hb t ht
  refine ⟨fun z ↦ div_nonneg (h0 i z) (hw z).le, ?_⟩
  have he : ∀ z, w z * heatDensity w a i t z = heat (rateLap w a) t i z := by
    intro z
    unfold heatDensity
    field_simp [ne_of_gt (hw z)]
  simp_rw [he]
  exact hrow i

end KiwiLean.S0001.Cut
#print axioms KiwiLean.S0001.Cut.physical_heat_stochastic
#print axioms KiwiLean.S0001.Cut.heatDensity_nonneg_mass
