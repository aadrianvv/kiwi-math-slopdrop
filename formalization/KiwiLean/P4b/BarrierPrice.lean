import KiwiLean.P4b.OrthantEnergy
import KiwiLean.P4b.GaussianModel
import KiwiLean.P4b.GridDomination

/-! A decaying level has sublinear log-cost, uniformly in the finite mesh.
The rank-one kernel of the barrier is dominated by a summable kernel. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory ProbabilityTheory Real

private lemma toll_bound {p z D δ : ℝ} (hp : 0 < p) (hD : 0 < D) (hd : 0 < δ)
    (hz : z^2 ≤ D * (4 * -log p)) :
    p * exp z ≤ exp (D/δ) * p ^ (1-δ) := by
  rw [rpow_def_of_pos hp,← exp_add]
  calc
    _ = exp (log p + z) := by rw [exp_add,exp_log hp]
    _ ≤ _ := exp_le_exp.mpr (by
      have hh : z ≤ δ * -log p + D / δ := by
        rw [← sub_le_iff_le_add',le_div_iff₀ hd]
        apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*D by positivity)
        linarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg δ),sq_nonneg (δ*z-2*D)]
      linarith)

theorem barrier_price {a c r : ℝ} (ha : 0 < a) (hc : 0 < c) (hl : 0 < r) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ι : Type} [Fintype ι] (t : ι → ℝ)
      {μ : Measure (ι → ℝ)} {A : ι → ι → ℝ}, Centered μ A →
      (∀ i, 0 ≤ t i) → (∀ i, A i i = 1) → (∀ i j, 0 ≤ A i j) →
      (∀ i j, |t i - t j| ≤ 1 → a ≤ A i j) → ∀ {δ : ℝ}, 0 < δ →
      Orthant id μ (fun i ↦ c * exp (-r * t i)) ≤
        exp (D/δ) * Orthant id μ 0 ^ (1-δ) := by
  obtain ⟨D,hD,hbound⟩ := grid_domination ha (mul_pos hc hc) hl
  refine ⟨D,hD,?_⟩
  intro ι _ t μ A h ht hd hn hloc δ hδ
  let b := fun i ↦ c * exp (-r * t i)
  have he (i j) : b i * b j ≤ c*c*exp (-r * |t i-t j|) := by
    unfold b
    rw [mul_mul_mul_comm,← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (mul_pos hc hc).le
    rw [← mul_add]
    refine mul_le_mul_of_nonpos_left (abs_le.mpr ⟨?_,?_⟩) (neg_nonpos.mpr hl.le)
    · linarith [ht i]
    · linarith [ht j]
  obtain ⟨hp,w,hw,hgrad,hq⟩ := orthant_energy h.law h.mean h.covar hd hn
  refine (hgrad b).trans (toll_bound hp hD hδ ?_)
  have hz : (∑ i, w i * b i)^2 = ∑ i, ∑ j, w i * w j * (b i*b j) := by
    rw [sq,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hz]
  exact (hbound t A (fun i j ↦ b i*b j) hn hloc he w hw).trans
    (mul_le_mul_of_nonneg_left hq hD.le)

#print axioms barrier_price
end KiwiLean.P4b.Gauss
