import KiwiLean.R412.LPState

/-!
# R412: arithmetic precision inside the perceptron

During a pass all coordinates have the same denominator. Every
partial inner product, not just its final value, has denominator
dividing the square of that number. This covers comparisons used
when a bad row is sought and the row-norm tests during doubling.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Adaptive.Rescale

variable {ι : Type*} {m d e s t b k : ℕ} {x y : Point m}

lemma coord_bound (hx : size x ≤ ((2:ℚ)^s)^2) (j : Fin m) : |x j| ≤ 2^s := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  exact (size_coord _ _).trans hx

lemma partial_dot_bits (hd : 0 < d) (hd' : d ≤ 2^b)
    (hx : Fixed d x) (hy : Fixed d y)
    (hu : size x ≤ ((2:ℚ)^s)^2) (hv : size y ≤ ((2:ℚ)^t)^2) (S : Finset (Fin m)) :
    Short (b+b+(m+(s+t))) (∑ j ∈ S, x j * y j) := by
  have hc : Clears (d*d) (∑ j ∈ S, x j * y j) :=
    Clears.sum S (fun j _ => (hx j).mul (hy j))
  obtain ⟨z,hz⟩ := hc
  apply Short.combine
  · rw [pow_add]
    exact (ExactLP.denominator_of_int (Nat.mul_pos hd hd) hz).trans (Nat.mul_le_mul hd' hd')
  rw [pow_add,pow_add]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ S, ((2:ℚ)^s * 2^t) := sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (coord_bound hu j) (coord_bound hv j) (abs_nonneg _) (by positivity)
    _ = S.card * ((2:ℚ)^s * 2^t) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast ((show S.card ≤ m by simpa using card_le_univ S).trans Nat.lt_two_pow_self.le)

lemma doubling_size_eq {x : Point m} (hx : size x ≤ 1) (k : ℕ) :
    size (mult (factor x k) x) ≤ ((2:ℚ)^1)^2 := by
  rw [size_mult]
  norm_num
  exact factor_upper hx k

lemma run_energy {a : ι → Point m} (ha : ∀ i, size (a i) ≤ 4)
    (order : List ι) (hk : k ≤ t) :
    size (run a order k).1 ≤ ((2:ℚ)^(t+1))^2 := by
  refine (run_size ha order k).trans ?_
  have he : (k:ℚ) ≤ 2^t := by exact_mod_cast hk.trans Nat.lt_two_pow_self.le
  rw [pow_succ (2:ℚ) t]
  nlinarith [show (1:ℚ) ≤ 2^t from one_le_pow₀ (by norm_num)]

theorem Ready.comparisons {a : ι → Point m} (H : Ready a b) (order : List ι)
    (L : ℕ) (hk : k ≤ t) (i : ι) (S : Finset (Fin m)) :
    let v := fun j => normalized L (a j)
    let u := (run v order k).1
    Short (b+b+(m+(1+(t+1)))) (∑ j ∈ S, v i j * u j) := by
  obtain ⟨d,hd,hd',hg⟩ := H.fixed
  exact partial_dot_bits hd hd' ((hg i).normal L)
    (Fixed.run_grid (fun i => (hg i).normal L) order k)
    (doubling_size_eq (H.bound i) (L+1))
    (run_energy (fun i => normal_upper (H.bound i) L) order hk) S

#print axioms partial_dot_bits
#print axioms Ready.comparisons
end KiwiLean.R412.Adaptive.Rescale
