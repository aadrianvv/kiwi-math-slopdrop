import KiwiLean.R552.BlockReversal
import KiwiLean.R552.ProfileTransfer

/-!
# Finite coefficients imply every required truncation bound

The graph input is only a comparison of counts at each defect. This
file justifies the box limit used for the analytic transfer without any
interchange of infinite sums or an assumption of uniform convergence.
-/

set_option autoImplicit false
noncomputable section
open Finset Polynomial
open scoped Nat
namespace KiwiLean.R552.Profile

lemma normalized_expansion {q d : ℕ} (hd : 0 < d) {P : ℕ[X]} (hP : P.natDegree ≤ q*d)
    {t : ℝ} (ht : 0 < t) :
    normalized q d P t =
      ∑ b ∈ range (q*d+1), normalizedCoeff q d b P * t^(2*b) := by
  rw [normalized, value, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hP),
    ← sum_range_reflect, mul_sum, sum_div]
  refine sum_congr rfl fun b hb => ?_
  have h : b ≤ q*d := Nat.le_of_lt_succ (mem_range.mp hb)
  have he : (t^2 / d)^(q*d) * (d/t^2)^(q*d-b) = (t^2 / d)^b := by
    have hg : (t^2 / d : ℝ) ≠ 0 := by positivity
    rw [show (d : ℝ)/t^2 = (t^2 / (d : ℝ))⁻¹ from (inv_div _ _).symm,
      inv_pow,← pow_sub₀ _ hg (Nat.sub_le _ b), Nat.sub_sub_self h]
  rw [Nat.succ_sub_one,mul_left_comm,he,normalizedCoeff,pow_mul,div_pow]
  change ((P.coeff (q*d-b) : ℝ) * ((t^2)^b / (d : ℝ)^b)) / (d ! : ℝ)^q = _
  ring

variable {α : Type*} [Fintype α] {q s : ℕ}

def slice (u : Shape (Fin q)) (A : (Fin q → ℕ) → ℝ) (b : ℕ) : ℝ :=
  if u.shift ≤ b then ∑ j ∈ piAntidiag univ (b - u.shift), A j else 0

def retainedCoeff (u : α → Shape (Fin q)) (A : α → (Fin q → ℕ) → ℝ) (b : ℕ) : ℝ :=
  ∑ a, slice (u a) (A a) b

lemma retainedCoeff_target {u : α → Shape (Fin q)} (hs : ∀ a, (u a).shift ≤ s)
    (A : α → (Fin q → ℕ) → ℝ) : retainedCoeff u A s = target u A s := by
  simp only [retainedCoeff, target, slice, hs, ite_true]

private lemma slice_bound {u : Shape (Fin q)} {A : (Fin q → ℕ) → ℝ}
    (hA : ∀ j, 0 ≤ A j) (r b : ℕ) :
    ∑ j ∈ (Fintype.piFinset (fun _ : Fin q => range r)).filter
      (fun j => u.shift + ∑ i, j i = b), A j ≤ slice u A b := by
  rw [slice]
  split_ifs with h
  · apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hA j)
    intro j hj
    have hz : u.shift + ∑ i, j i = b := (mem_filter.mp hj).2
    exact mem_piAntidiag.mpr ⟨by exact Nat.eq_sub_of_add_eq' hz,fun _ _ => mem_univ _⟩
  · have he : (Fintype.piFinset (fun _ : Fin q => range r)).filter
        (fun j => u.shift + ∑ i, j i = b) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun j hj => ?_
      have hz : u.shift + ∑ i, j i = b := (mem_filter.mp hj).2
      omega
    rw [he,sum_empty]

private lemma box_single_le {u : Shape (Fin q)} {A : (Fin q → ℕ) → ℝ}
    (hA : ∀ j, 0 ≤ A j) {r N : ℕ} (hN : u.shift + q*r ≤ N) {t : ℝ} (ht : 0 < t) :
    t^(2*u.shift) * (∑ j ∈ Fintype.piFinset (fun _ : Fin q => range r), A j * ∏ i, t^(2*j i))
      ≤ ∑ b ∈ range (N+1), slice u A b * t^(2*b) := by
  let T := Fintype.piFinset (fun _ : Fin q => range r)
  let f (j : Fin q → ℕ) := u.shift + ∑ i, j i
  have hm : ∀ j ∈ T, f j ∈ range (N+1) := by
    intro j hj
    have h : ∑ i, j i ≤ q*r := by
      simpa using sum_le_sum (s := univ) (fun i _ =>
        (mem_range.mp (Fintype.mem_piFinset.mp hj i)).le)
    exact mem_range.mpr (Nat.lt_succ_of_le (le_trans (Nat.add_le_add_left h _) hN))
  rw [mul_sum, ← sum_fiberwise_of_maps_to hm]
  apply sum_le_sum
  intro b _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (slice_bound (u := u) hA r b)
    (show 0 ≤ t^(2*b) by positivity))
  rw [sum_mul]
  apply le_of_eq
  refine sum_congr rfl fun j hj => ?_
  have hb : u.shift + ∑ i, j i = b := (mem_filter.mp hj).2
  rw [← hb,mul_add,pow_add,prod_pow_eq_pow_sum,← mul_sum]
  ring

theorem box_le_normalized {u : α → Shape (Fin q)} {A : α → (Fin q → ℕ) → ℝ}
    (hA : ∀ a j, 0 ≤ A a j) (hs : ∀ a, (u a).shift ≤ s)
    {d r : ℕ} (hd : 0 < d) (hr : s + q*r ≤ q*d)
    {P : ℕ[X]} (hP : P.natDegree ≤ q*d)
    (hm : ∀ b ≤ q*d, retainedCoeff u A b ≤ normalizedCoeff q d b P)
    {t : ℝ} (ht : 0 < t) : box u A r t ≤ normalized q d P t := by
  rw [normalized_expansion hd hP ht]
  trans ∑ a, ∑ b ∈ range (q*d+1), slice (u a) (A a) b * t^(2*b)
  · exact sum_le_sum fun a _ => box_single_le (hA a) ((Nat.add_le_add_right (hs a) _).trans hr) ht
  · rw [sum_comm]
    refine sum_le_sum fun b hb => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hm b (Nat.le_of_lt_succ (mem_range.mp hb))) (by positivity)

#print axioms box_le_normalized
end KiwiLean.R552.Profile
