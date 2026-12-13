module

public import KiwiLean.P6a.GraphEntropyBasic

/-! Averaging linear functions over a tight clique law. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset Real
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x : V → ℝ} {w : Finset V → ℝ}

/-- Weighting by x cancels the prescribed marginals. -/
lemma marginal_average
    (hm : ∀ i, (∑ S : Finset V, if i ∈ S then w S else 0) * x i =
      1 / (Fintype.card V : ℝ)) (a : V → ℝ) :
    ∑ S, w S * ∑ i ∈ S, x i * a i = (∑ i, a i) / (Fintype.card V : ℝ) := by
  have eq (S : Finset V) : w S * ∑ i ∈ S, x i * a i =
      ∑ i, (if i ∈ S then w S else 0) * x i * a i := by
    simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter, mul_sum, mul_assoc]
  simp_rw [eq]
  rw [sum_comm]
  simp only [← sum_mul, hm, ← mul_sum]
  ring

namespace TightLaw

/-- Only cliques of positive weight are used in entropy averages. -/
def support (w : Finset V → ℝ) := univ.filter (fun S => 0 < w S)

lemma support_sum (l : TightLaw G x w) : ∑ S ∈ support w, w S = 1 :=
  (sum_filter_of_ne (fun S _ h => lt_of_le_of_ne (l.nonneg S) (Ne.symm h))).trans l.total

lemma support_average (l : TightLaw G x w) (a : V → ℝ) :
    ∑ S ∈ support w, w S * ∑ i ∈ S, x i * a i = (∑ i, a i) / (Fintype.card V : ℝ) := by
  refine Eq.trans ?_ (marginal_average l.marginal a)
  exact sum_filter_of_ne fun S _ h => lt_of_le_of_ne (l.nonneg S)
    (fun hs => h (by rw [← hs, zero_mul]))

/-- The tangent inequality for log, followed by averaging the constraints
on tight cliques, certifies optimality among positive feasible vectors. -/
theorem optimal [Nonempty V] (l : TightLaw G x w) {z : V → ℝ} (hz : ∀ i, 0 < z i)
    (hf : Feasible G z) : ∑ i, log (z i) ≤ ∑ i, log (x i) := by
  have tangent (i : V) : x i * (log (z i) - log (x i)) ≤ z i - x i := by
    have h := log_le_sub_one_of_pos (div_pos (hz i) (l.pos i))
    rw [log_div (hz i).ne' (l.pos i).ne'] at h
    have he := mul_le_mul_of_nonneg_right h (l.pos i).le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ (l.pos i).ne'] at he
    linarith only [he]
  have hN : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← sub_nonpos, ← sum_sub_distrib]
  rw [← zero_mul (Fintype.card V : ℝ), ← div_le_iff₀ hN]
  rw [← l.support_average (fun i => log (z i) - log (x i))]
  refine sum_nonpos fun S hS => mul_nonpos_of_nonneg_of_nonpos (l.nonneg S) ?_
  obtain ⟨cl, ht⟩ := l.tight S (mem_filter.mp hS).2
  refine (sum_le_sum (fun i _ => tangent i)).trans ?_
  rw [sum_sub_distrib, ht]
  exact sub_nonpos.mpr (hf S cl)

end TightLaw
end
end KiwiLean.P6a
