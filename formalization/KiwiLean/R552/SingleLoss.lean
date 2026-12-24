import KiwiLean.R552.SingleCounts

/-!
# Uniform loss for a prescribed non-block edge

In the sparse regime the degree is at least 4096; here 12 suffices.
The reversible two-site bounds give a loss of `1/(8(1+s/q))`, in
particular the `1/(64(1+s/q))` used in SPARSE (3).
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Sparse

variable {q d k s : ℕ}

def edgeCount (q d k : ℕ) : ℝ :=
  (k : ℝ) / (q * (d : ℝ)^2) * matchingCount (blockGraph q d) k

def loss (q s : ℕ) : ℝ := 1 / (8 * (1 + (s : ℝ)/q))

lemma edge_second (hd : 0 < d) (k : ℕ) (a : Fin q) :
    (d : ℝ)^2 * edgeCount q d (k+1) = second d k a := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fin.pos a)
  apply mul_left_cancel₀ hq.ne'
  rw [second_count,edgeCount,Nat.cast_add,Nat.cast_one]
  field_simp

lemma block_single (hd : 0 < d) (k : ℕ) (a : Fin q) :
    (completions d (bump a) (bump a) k : ℝ) = edgeCount q d (k+1) := by
  apply mul_left_cancel₀ (show (d : ℝ)^2 ≠ 0 by positivity)
  rw [single_pair hd,edge_second hd k a]
  simp [mixed,second,pow_two]

variable (hd : 12 ≤ d) (hs : 3*s ≤ q*d) (hk : k+1+s = q*d)
include hd hs hk

private lemma moment_bounds (a : Fin q) :
    2 * second d k a ≤ d * first d k a ∧
    second d k a ≤ 2 * (1 + (s : ℝ)/q) * first d k a := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Fin.pos a)
  have hq' : (0 : ℝ) < q := by linarith
  have hd' : (12 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : 3 * (s : ℝ) ≤ q * (d : ℝ) := by exact_mod_cast hs
  have hk' : (k : ℝ)+1+s = q*(d : ℝ) := by exact_mod_cast hk
  have hA : 2 * ((q : ℝ)*d-k+q) ≤ q*(d : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hd' hq'.le]
  have hB : (q : ℝ)*d-k+q ≤ q * (2 * (1 + (s : ℝ)/q)) := by
    rw [mul_left_comm,mul_add,mul_one,mul_div_cancel₀ _ hq'.ne']
    linarith [Nat.cast_nonneg (α := ℝ) s]
  constructor
  · apply le_of_mul_le_mul_left _ hq'
    rw [mul_left_comm]
    have h := mul_le_mul_of_nonneg_right hA (first_nonneg d k a)
    linarith [second_bound d k a]
  · apply le_of_mul_le_mul_left _ hq'
    rw [← mul_assoc (q : ℝ) (2 * _)]
    exact (second_bound d k a).trans (mul_le_mul_of_nonneg_right hB (first_nonneg d k a))

private lemma loss_bound (a : Fin q) :
    second d k a * loss q s ≤ first d k a / 4 := by
  rw [loss,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [(moment_bounds hd hs hk a).2]

theorem cross_loss {a b : Fin q} (hab : a ≠ b) :
    (completions d (bump a) (bump b) k : ℝ) ≤ edgeCount q d (k+1) * (1 - loss q s) := by
  have h : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast h
  have hU : second d k a / d ≤ first d k a / 2 := by
    rw [div_le_div_iff₀ hd' (by norm_num)]
    linarith [(moment_bounds hd hs hk a).1]
  apply le_of_mul_le_mul_left _ (pow_pos hd' 2)
  rw [single_pair h,← mul_assoc,edge_second h k a,mul_sub,mul_one]
  linarith [loss_bound hd hs hk a,pair_separation h k hab]

theorem same_loss (a : Fin q) :
    (completions d (bump a + bump a) 0 k : ℝ) ≤ edgeCount q d (k+1) * (1 - loss q s) := by
  have h : 0 < d := by omega
  have hd' : (12 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0 : ℝ) < d - 1 := by linarith
  let c : ℝ := completions d (bump a + bump a) 0 k
  have h1 : (d : ℝ)*(d-1)*c = second d k a - first d k a :=
    single_same (by omega) k a
  have h2 : (d : ℝ)^2 * c ≤ second d k a - first d k a/2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith [congrArg (fun x : ℝ => d*x) h1, (moment_bounds hd hs hk a).1,first_nonneg d k a]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (d : ℝ)^2 by positivity)
  rw [← mul_assoc (d^2 : ℝ),edge_second h k a,mul_sub,mul_one]
  change (d : ℝ)^2 * c ≤ _
  linarith [loss_bound hd hs hk a,first_nonneg d k a]

theorem one_wrong (a b : Fin q) :
    (completions d (bump a + bump b) 0 k : ℝ) ≤ edgeCount q d (k+1) * (1 - loss q s) := by
  by_cases hab : a = b
  · subst b; exact same_loss hd hs hk a
  · rw [distinct_sites d k hab]; exact cross_loss hd hs hk hab

#print axioms block_single
#print axioms cross_loss
#print axioms one_wrong
end KiwiLean.R552.Sparse
