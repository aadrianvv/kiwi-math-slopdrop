import KiwiLean.S0003.CapacitySplit
import Mathlib.Tactic

/-! Block Green-energy bounds with arbitrary interactions of either sign.
The bounds are uniform over all cluster mass assignments; attaining the
upper bound only requires the individual comparison energies at the
capacity-proportional masses. -/
namespace KiwiLean.S0003
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def blockEnergy (s q : ι → ℝ) (G : ι → ι → ℝ) : ℝ :=
  (∑ i, (s i)^2*q i) + ∑ i, ∑ j, s i*s j*G i j

omit [Nonempty ι] in
theorem crossEnergy_bounds (s : ι → ℝ) (G : ι → ι → ℝ) (δ : ℝ)
    (hs : ∀ i, 0 ≤ s i) (hsum : ∑ i, s i = 1)
    (hG : ∀ i j, |G i j| ≤ δ) :
    -(δ) ≤ (∑ i, ∑ j, s i*s j*G i j) ∧
      (∑ i, ∑ j, s i*s j*G i j) ≤ δ := by
  classical
  have heq : (∑ i, ∑ j, s i*s j*δ) = δ := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
  have hlow : ∑ i, ∑ j, s i*s j*(-δ) ≤ ∑ i, ∑ j, s i*s j*G i j :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hG i j)) (mul_nonneg (hs i) (hs j))
  have hhigh : (∑ i, ∑ j, s i*s j*G i j) ≤ ∑ i, ∑ j, s i*s j*δ :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (le_of_abs_le (hG i j)) (mul_nonneg (hs i) (hs j))
  simp_rw [mul_neg, Finset.sum_neg_distrib] at hlow
  rw [heq] at hlow hhigh
  exact ⟨hlow,hhigh⟩

theorem blockEnergy_lower (C s q : ι → ℝ) (G : ι → ι → ℝ) (ε δ : ℝ)
    (hC : ∀ i, 0 < C i) (hs : ∀ i, 0 ≤ s i) (hsum : ∑ i, s i = 1)
    (hε : ε ≤ 1) (hq : ∀ i, (1-ε)/C i ≤ q i)
    (hG : ∀ i j, |G i j| ≤ δ) :
    (1-ε)/(∑ i, C i)-δ ≤ blockEnergy s q G := by
  classical
  have hcross := (crossEnergy_bounds s G δ hs hsum hG).1
  have hsumQ : ∑ i, (s i)^2*((1-ε)/C i) ≤ ∑ i, (s i)^2*q i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq i) (sq_nonneg _)
  have heq : (∑ i, (s i)^2*((1-ε)/C i)) = (1-ε) * ∑ i, (s i)^2/C i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq] at hsumQ
  have hmin := mul_le_mul_of_nonneg_left (capacitySplit C s hC hsum) (sub_nonneg.mpr hε)
  unfold blockEnergy
  rw [div_eq_mul_inv] at *
  linarith

theorem blockEnergy_upper_at_proportional (C q : ι → ℝ) (G : ι → ι → ℝ) (ε δ : ℝ)
    (hC : ∀ i, 0 < C i) (hq : ∀ i, q i ≤ (1+ε)/C i)
    (hG : ∀ i j, |G i j| ≤ δ) :
    ∃ s : ι → ℝ, (∀ i, 0 < s i) ∧ (∑ i, s i = 1) ∧
      blockEnergy s q G ≤ (1+ε)/(∑ i, C i)+δ := by
  classical
  obtain ⟨s,hs,hsum,he⟩ := capacitySplit_attained C hC
  refine ⟨s,hs,hsum,?_⟩
  have hcross := (crossEnergy_bounds s G δ (fun i => (hs i).le) hsum hG).2
  have hsumQ : ∑ i, (s i)^2*q i ≤ ∑ i, (s i)^2*((1+ε)/C i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq i) (sq_nonneg _)
  have heq : (∑ i, (s i)^2*((1+ε)/C i)) = (1+ε) * ∑ i, (s i)^2/C i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq,he] at hsumQ
  unfold blockEnergy
  rw [div_eq_mul_inv] at *
  linarith

#print axioms crossEnergy_bounds
#print axioms blockEnergy_lower
#print axioms blockEnergy_upper_at_proportional
end
end KiwiLean.S0003
