import KiwiLean.R412.LPStrictRows

/-!
# R412: the explicit bit parameter of a strict feasibility call

Each vector is divided by a power of two depending only on the
coefficient budget and the dimension. The induced loss of margin
is additive in the exponent.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Adaptive.ExactLP
open Rescale

variable {ι : Type*} {m s : ℕ} {P : System ι m} {δ : ℚ} {x : Point m}

lemma margin_le (b : ℕ) : margin b ≤ 1 :=
  (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))

lemma margin_add (b c : ℕ) : margin (b+c) = margin b * margin c := by
  rw [margin,margin,margin,pow_add,one_div,one_div,one_div,mul_inv]

lemma scale_size (h : ∀ i, |x i| ≤ (2:ℚ)^s) :
    size (mult (margin (s+m)) x) ≤ 1 := by
  have hh : size x ≤ ((2:ℚ)^(s+m))^2 := by
    calc
      _ ≤ ∑ _ : Fin m, ((2:ℚ)^s)^2 :=
        sum_le_sum fun i _ => by
          have he := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
          rw [sq_abs,pow_two (x i)] at he
          exact he
      _ = m * ((2:ℚ)^s)^2 := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ ((2:ℚ)^m)^2 * ((2:ℚ)^s)^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hm : (m:ℚ) ≤ 2^m := by exact_mod_cast Nat.lt_two_pow_self.le
        exact hm.trans (by
          rw [pow_two]
          exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
      _ = _ := by rw [← mul_pow,← pow_add,add_comm]
  rw [size_mult,margin]
  field_simp
  exact hh

lemma pack_size (h : ∀ i, |x i| ≤ 2) :
    size (mult (margin (m+1)) (pack 1 (mult (1/2) x))) ≤ 1 := by
  rw [show margin (m+1) = margin (0+(m+1)) by rw [zero_add]]
  apply scale_size
  intro i
  cases i using Fin.cases with
  | zero => simp [pack]
  | succ i =>
    simp only [pack,Fin.cons_succ,mult,pow_zero]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℚ) < 1/2)]
    linarith [h i]

lemma affine_entries (h : P.bits s) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (i : Row ι m) (j : Fin (m+1)) : |affine P δ i j| ≤ (2:ℚ)^(s+2) := by
  rw [pow_add]
  have hp : (1:ℚ) ≤ 2^s := one_le_pow₀ (by norm_num)
  have he (k : Fin (m+1)) : |unit k j| ≤ 1 := by unfold unit; split <;> norm_num
  rcases i with i|i|i
  · cases j using Fin.cases with
    | zero =>
      simp only [affine,pack,Fin.cons_zero]
      exact (abs_add_le ..).trans (by rw [abs_of_nonneg hδ]; linarith [(h i).1.bound])
    | succ j =>
      simp only [affine,pack,Fin.cons_succ,mult]
      rw [abs_mul]
      norm_num
      linarith [((h i).2 j).bound]
  · rw [affine]
    split
    · linarith [he 0]
    rw [Pi.add_apply,mult]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℚ) ≤ 2)]
    linarith [he 0,he i]
  rw [affine]
  split
  · linarith [he 0]
  rw [Pi.sub_apply,mult]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℚ) ≤ 2)]
  linarith [he 0,he i]

#print axioms affine_entries
#print axioms scale_size
end KiwiLean.R412.Adaptive.ExactLP
