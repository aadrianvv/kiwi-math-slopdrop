import KiwiLean.R552.VacancyDrift

/-!
# Vacancy moments in the completion-size law

All moments are unnormalized. `law d k` describes matchings of size k,
one less than the final size when comparing single-edge insertions.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Sparse

variable {q : ℕ}

def first (d k : ℕ) (a : Fin q) := law d k (fun j => vac d j a)
def second (d k : ℕ) (a : Fin q) := law d k (fun j => vac d j a ^ 2)
def mixed (d k : ℕ) (a b : Fin q) := law d k (fun j => vac d j a * vac d j b)

lemma first_nonneg (d k : ℕ) (a : Fin q) : 0 ≤ first d k a := by
  refine sum_nonneg fun j _ => ?_
  by_cases h : mass d j = 0
  · simp [h]
  exact mul_nonneg (mass_nonneg _ _) (feasible h a).1

lemma second_nonneg (d k : ℕ) (a : Fin q) : 0 ≤ second d k a :=
  sum_nonneg fun _ _ => mul_nonneg (mass_nonneg _ _) (sq_nonneg _)

lemma first_same (d k : ℕ) (a b : Fin q) : first d k a = first d k b :=
  law_identical d k a b id

lemma second_same (d k : ℕ) (a b : Fin q) : second d k a = second d k b :=
  law_identical d k a b (· ^ 2)

lemma spread_eq (d k : ℕ) (a b : Fin q) :
    law d k (fun j => (vac d j a - vac d j b)^2) =
      2 * (second d k a - mixed d k a b) := by
  have he (j : Fin q → ℕ) :
      (vac d j a - vac d j b)^2 = vac d j a ^ 2 + vac d j b ^ 2 -
        2 * (vac d j a * vac d j b) := by ring
  simp_rw [he]
  rw [law_sub,law_add,law_mul]
  change second d k a + second d k b - 2 * mixed d k a b = _
  rw [second_same d k b a]
  ring

lemma mixed_le (d k : ℕ) (a b : Fin q) : mixed d k a b ≤ second d k a := by
  have hh : 0 ≤ law d k (fun j => (vac d j a - vac d j b)^2) :=
    sum_nonneg fun _ _ => mul_nonneg (mass_nonneg _ _) (sq_nonneg _)
  rw [spread_eq] at hh
  linarith

lemma pair_moments (d k : ℕ) (a b : Fin q) :
    second d k a - mixed d k a b ≤ first d k a := by
  have h := spread_upper d k a b
  rw [spread_eq,law_add] at h
  change _ ≤ first d k a + first d k b at h
  rw [first_same d k b a] at h
  linarith

lemma pair_separation {d : ℕ} (hd : 0 < d) (k : ℕ) {a b : Fin q} (hab : a ≠ b) :
    first d k a - second d k a / d ≤ 2 * (second d k a - mixed d k a b) := by
  have h := spread_lower hd k hab
  rw [spread_eq,law_sub,law_div,law_add,law_div] at h
  change (first d k a + first d k b)/2 - mixed d k a b / d ≤ _ at h
  rw [first_same d k b a,add_self_div_two] at h
  exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_right (mixed_le d k a b)
    (Nat.cast_nonneg _)) _) h

lemma sum_law (d k : ℕ) (F : Fin q → (Fin q → ℕ) → ℝ) :
    (∑ i, law d k (F i)) = law d k (fun j => ∑ i, F i j) := by
  simp only [law,mul_sum]
  exact sum_comm

lemma total_vac {k : ℕ} {j : Fin q → ℕ} (hj : j ∈ piAntidiag univ k) (d : ℕ) :
    ∑ i, vac d j i = (q : ℝ) * d - k := by
  have h : ∑ i, j i = k := (mem_piAntidiag.mp hj).1
  simp [vac,sum_sub_distrib,← Nat.cast_sum,h]

lemma mixed_sum (d k : ℕ) (a : Fin q) :
    ∑ b, mixed d k a b = ((q : ℝ) * d - k) * first d k a := by
  unfold mixed first
  rw [sum_law _ _ (fun b j => vac d j a * vac d j b),← law_mul]
  unfold law
  refine sum_congr rfl fun j hj => ?_
  dsimp only
  rw [← mul_sum,total_vac hj,mul_comm (vac d j a)]

theorem second_bound (d k : ℕ) (a : Fin q) :
    (q : ℝ) * second d k a ≤ ((q : ℝ)*d-k+q) * first d k a := by
  have h := sum_le_sum (s := univ) (fun b _ => pair_moments d k a b)
  rw [sum_sub_distrib,mixed_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  linarith

/-- Count a matching plus a marked edge by the block of that edge. -/
theorem second_count (d k : ℕ) (a : Fin q) :
    (q : ℝ) * second d k a =
      (k+1 : ℝ) * (matchingCount (blockGraph q d) (k+1) : ℝ) := by
  have he (i : Fin q) : second d k a = law d (k+1) (fun j => (j i : ℝ)) := by
    rw [second_same d k a i]
    simpa [second] using (law_mark d k i (fun _ => 1)).symm
  have he' := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_law _ _ (fun i j => (j i : ℝ))] at he'
  rw [he',← law_one,← law_mul]
  unfold law
  refine sum_congr rfl fun j hj => ?_
  have h : ∑ i, j i = k + 1 := (mem_piAntidiag.mp hj).1
  dsimp only
  rw [← Nat.cast_sum,h,Nat.cast_add,Nat.cast_one,mul_one]

#print axioms second_bound
#print axioms second_count
end KiwiLean.R552.Sparse
