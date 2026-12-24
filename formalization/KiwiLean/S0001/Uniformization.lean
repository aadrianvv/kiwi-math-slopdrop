import KiwiLean.S0001.HittingSeries

open scoped BigOperators Topology
namespace KiwiLean.S0001.Uniformization
open HittingSeries
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The transition matrix obtained by uniformizing a rate `a x z / w x`
with Poisson clock of rate `r`. Diagonal weights do not affect the killed generator. -/
def transition (a : V → V → ℝ) (w : V → ℝ) (r : ℝ) (x z : V) : ℝ :=
  a x z / (r * w x) + if x = z then 1 - (∑ j, a x j) / (r * w x) else 0

theorem transition_nonnegative (a : V → V → ℝ) (w : V → ℝ) (r : ℝ)
    (ha : ∀ x z, 0 ≤ a x z) (hw : ∀ x, 0 < w x) (hr : 0 < r)
    (hcap : ∀ x, ∑ z, a x z ≤ r * w x) : ∀ x z, 0 ≤ transition a w r x z := by
  intro x z
  have hdiv := div_nonneg (ha x z) (mul_nonneg hr.le (hw x).le)
  unfold transition
  split
  · have hb : (∑ j, a x j) / (r * w x) ≤ 1 := (div_le_one (mul_pos hr (hw x))).mpr (hcap x)
    linarith
  · linarith

theorem transition_row_sum (a : V → V → ℝ) (w : V → ℝ) (r : ℝ) (x : V) :
    ∑ z, transition a w r x z = 1 := by
  simp only [transition, Finset.sum_add_distrib]
  have hs : (∑ z, a x z / (r * w x)) = (∑ z, a x z) / (r * w x) := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have hd : (∑ z, if x = z then 1 - (∑ j, a x j) / (r * w x) else 0) =
      1 - (∑ j, a x j) / (r * w x) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  rw [hs, hd]
  ring

lemma row_action (a : V → V → ℝ) (w h : V → ℝ) (r : ℝ) (x : V)
    (hr : r ≠ 0) (hw : w x ≠ 0) :
    (∑ z, transition a w r x z * (r * h z)) =
      r * h x - (∑ z, a x z * (h x - h z)) / w x := by
  simp only [transition, add_mul, Finset.sum_add_distrib]
  have hd : (∑ z, (if x = z then 1 - (∑ j, a x j) / (r * w x) else 0) * (r * h z)) =
      (1 - (∑ j, a x j) / (r * w x)) * (r * h x) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  rw [hd]
  have hmain : (∑ z, a x z / (r * w x) * (r * h z)) = (∑ z, a x z * h z) / w x := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _; field_simp [hr,hw]
  rw [hmain]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  field_simp [hr,hw]
  ring

/-- A nonnegative Dirichlet solution is the expected step-count hitting time
of the uniformized chain divided by the clock rate. This proves summability
from finite Poisson solvability, without a separate uniform mixing hypothesis. -/
theorem uniformization_hitting_series (a : V → V → ℝ) (w h : V → ℝ) (r : ℝ) (y : V)
    (ha : ∀ x z, 0 ≤ a x z) (hw : ∀ x, 0 < w x) (hr : 0 < r)
    (hcap : ∀ x, ∑ z, a x z ≤ r * w x)
    (h0 : ∀ x, 0 ≤ h x) (hy : h y = 0)
    (heq : ∀ x ≠ y, (∑ z, a x z * (h x - h z)) = w x) (x : V) :
    HasSum (fun n => (evolve (step (transition a w r) y) n (alive y) x) / r) (h x) := by
  let g : V → ℝ := fun z => r * h z
  have g0 : 0 ≤ g := by intro z; exact mul_nonneg hr.le (h0 z)
  obtain ⟨u, _, humax⟩ := Finset.exists_max_image Finset.univ g ⟨y, Finset.mem_univ _⟩
  have gh : g ≤ g u • alive y := by
    intro z; by_cases hz : z = y
    · subst z; simp [g, hy, alive]
    · simpa [alive, hz] using humax z (Finset.mem_univ _)
  have geq : g = alive y + step (transition a w r) y g := by
    ext z
    by_cases hz : z = y
    · subst z; simp [g, hy, alive, step_apply]
    · simp only [g, Pi.add_apply, alive, step_apply, hz, ite_false]
      rw [row_action a w h r z hr.ne' (hw z).ne', heq z hz, div_self (hw z).ne']
      ring
  have hs := survival_series_eq (transition a w r) y g (g u)
      (transition_nonnegative a w r ha hw hr hcap) g0 gh geq x
  convert hs.div_const r using 1
  · simp [g, hr.ne']

end
end KiwiLean.S0001.Uniformization

#print axioms KiwiLean.S0001.Uniformization.uniformization_hitting_series
