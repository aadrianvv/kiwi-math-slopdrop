import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Tactic

/-!
# Strict comparison of the imbalanced vacancy coefficients

Split the imbalance vector into two lists of the same total. Log-convexity
of factorials and the arithmetic-geometric mean inequality bound each
summand by the average of two shifted balanced summands. For two or more
blocks the shift misses a positive summand. In a single block the first
inequality itself is strict.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Nat

namespace KiwiLean.R552.Profile

def site (l j : ℕ) : ℝ := ((j ! : ℝ) * ((j+l)! : ℝ))⁻¹

lemma site_pos (l j : ℕ) : 0 < site l j := by
  unfold site
  positivity

private lemma strict_factorial {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (j : ℕ) :
    (j+a)! * (j+b)! < j ! * (j+(a+b))! := by
  have ht : (j+1).ascFactorial b < (j+a+1).ascFactorial b := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.ascFactorial_pos _ b))
      (Nat.mul_le_mul_left _ (Nat.ascFactorial_le _ (by omega)))
  rw [← Nat.add_assoc, ← Nat.factorial_mul_ascFactorial (j+a),
    ← Nat.factorial_mul_ascFactorial j b, Nat.mul_left_comm (j+a)!]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left ht (Nat.factorial_pos _))
    (Nat.factorial_pos _)

private lemma site_shift_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (j : ℕ) :
    site (a+b) j < ((j+a)! : ℝ)⁻¹ * ((j+b)! : ℝ)⁻¹ := by
  rw [site, ← mul_inv]
  apply (inv_lt_inv₀ (by positivity) (by positivity)).mpr
  exact_mod_cast strict_factorial ha hb j

lemma site_shift (a b j : ℕ) :
    site (a+b) j ≤ ((j+a)! : ℝ)⁻¹ * ((j+b)! : ℝ)⁻¹ := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [site,mul_comm]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [site,mul_comm]
  exact (site_shift_lt ha hb j).le

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def weight (l j : ι → ℕ) : ℝ := ∏ i, site (l i) (j i)

def mass (l : ι → ℕ) (s : ℕ) : ℝ :=
  ∑ j ∈ piAntidiag univ s, weight l j

omit [DecidableEq ι] in
lemma weight_pos (l j : ι → ℕ) : 0 < weight l j :=
  prod_pos fun _ _ => site_pos _ _

omit [DecidableEq ι] in
private lemma positive_entry {a : ι → ℕ} (ha : 0 < ∑ i, a i) : ∃ i, 0 < a i := by
  by_contra! h
  have : ∑ i, a i ≤ 0 := by simpa using sum_le_sum (s := univ) (fun i _ => h i)
  exact ha.not_ge this

lemma split_sum {p : ℕ} {l : ι → ℕ} (hp : p ≤ ∑ i, l i) :
    ∃ a : ι → ℕ, a ≤ l ∧ ∑ i, a i = p := by
  induction p with
  | zero => exact ⟨0,fun _ => Nat.zero_le _,by simp⟩
  | succ p ih =>
    obtain ⟨a,hal,ha⟩ := ih (by omega)
    have h : ∃ i, a i < l i := by
      by_contra! h'
      have := sum_le_sum (s := univ) (fun i _ => h' i)
      omega
    obtain ⟨i,hi⟩ := h
    refine ⟨fun k => a k + if k = i then 1 else 0, ?_, ?_⟩
    · intro k
      by_cases hk : k = i
      · subst k
        simpa using hi
      · simpa [hk] using hal k
    · simp [sum_add_distrib,ha]

lemma split_half {p : ℕ} {l : ι → ℕ} (hl : ∑ i, l i = 2*p) :
    ∃ a b : ι → ℕ, l = a+b ∧ ∑ i, a i = p ∧ ∑ i, b i = p := by
  obtain ⟨a,hal,ha⟩ := split_sum (l := l) (p := p) (by omega)
  let b := fun i => l i - a i
  have he : l = a + b := funext fun i => (Nat.add_sub_of_le (hal i)).symm
  refine ⟨a,b,he,ha,?_⟩
  rw [he] at hl
  simp only [Pi.add_apply, sum_add_distrib] at hl
  omega

private def half (j : ι → ℕ) : ℝ := ∏ i, ((j i)! : ℝ)⁻¹

omit [DecidableEq ι] in
private lemma balanced (j : ι → ℕ) : weight 0 j = half j ^ 2 := by
  simp [weight,site,half,sq,prod_mul_distrib]

omit [DecidableEq ι] in
private lemma weight_shift (a b j : ι → ℕ) :
    2 * weight (a+b) j ≤ weight 0 (j+a) + weight 0 (j+b) := by
  have h : weight (a+b) j ≤ half (j+a) * half (j+b) := by
    rw [half,half,← prod_mul_distrib]
    apply prod_le_prod₀ (fun _ _ => (site_pos _ _).le) (fun _ _ => site_shift _ _ _)
  rw [balanced,balanced]
  nlinarith [sq_nonneg (half (j+a) - half (j+b))]

omit [DecidableEq ι] in
private lemma weight_shift_lt (a b j : ι → ℕ) {i : ι} (ha : 0 < a i) (hb : 0 < b i) :
    2 * weight (a+b) j < weight 0 (j+a) + weight 0 (j+b) := by
  have h : weight (a+b) j < half (j+a) * half (j+b) := by
    rw [half,half,← prod_mul_distrib]
    exact prod_lt_prod₀ (fun _ _ => site_pos _ _) (fun _ _ => site_shift _ _ _)
      ⟨i,mem_univ _,site_shift_lt ha hb _⟩
  rw [balanced,balanced]
  nlinarith [sq_nonneg (half (j+a) - half (j+b))]

private lemma shift_subset {a : ι → ℕ} {p : ℕ} (ha : ∑ i, a i = p) (s : ℕ) :
    (piAntidiag univ s).map (addRightEmbedding a) ⊆ piAntidiag univ (s+p) := by
  intro j hj
  obtain ⟨j,hmem,rfl⟩ := mem_map.mp hj
  simp [sum_add_distrib, (mem_piAntidiag.mp hmem).1, ha]

private lemma shift_le {a : ι → ℕ} {p : ℕ} (ha : ∑ i, a i = p) (s : ℕ) :
    ∑ j ∈ piAntidiag univ s, weight 0 (j+a) ≤ mass (0 : ι → ℕ) (s+p) := by
  simpa [mass] using sum_le_sum_of_subset_of_nonneg (f := weight 0)
    (shift_subset ha s) (fun _ _ _ => (weight_pos _ _).le)

private lemma shift_lt [Nontrivial ι] {a : ι → ℕ} {p : ℕ} (ha : ∑ i, a i = p)
    (hp : 0 < p) (s : ℕ) :
    ∑ j ∈ piAntidiag univ s, weight 0 (j+a) < mass (0 : ι → ℕ) (s+p) := by
  obtain ⟨i,hi⟩ := positive_entry (ha.symm ▸ hp : 0 < ∑ i, a i)
  obtain ⟨k,hk⟩ := exists_ne i
  let v : ι → ℕ := fun x => if x = k then s+p else 0
  have hv : v ∈ piAntidiag univ (s+p) := by simp [v]
  have hne : v ∉ (piAntidiag univ s).map (addRightEmbedding a) := by
    intro h
    obtain ⟨j,_,hj⟩ := mem_map.mp h
    have := congrFun hj i
    simp [v,hk.symm] at this
    omega
  simpa [mass] using sum_lt_sum_of_subset (f := weight 0) (shift_subset ha s) hv hne
    (weight_pos _ _) (fun _ _ _ => (weight_pos _ _).le)

lemma compositions_nonempty [Nonempty ι] (s : ℕ) :
    (piAntidiag (univ : Finset ι) s).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨fun x => if x = i then s else 0, by simp⟩

lemma mass_pos [Nonempty ι] (l : ι → ℕ) (s : ℕ) : 0 < mass l s :=
  sum_pos (fun _ _ => weight_pos _ _) (compositions_nonempty s)

/-- Equation (6) in the rescaling `z=q*t²`, with coefficient index `s+p`. -/
theorem imbalance_strict {p : ℕ} {l : ι → ℕ} (hl : ∑ i, l i = 2*p)
    (hp : 0 < p) (s : ℕ) : mass l s < mass (0 : ι → ℕ) (s+p) := by
  obtain ⟨a,b,rfl,ha,hb⟩ := split_half hl
  have h : 2 * mass (a+b) s ≤
      (∑ j ∈ piAntidiag univ s, weight 0 (j+a)) + ∑ j ∈ piAntidiag univ s, weight 0 (j+b) := by
    rw [mass, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => weight_shift a b j
  rcases subsingleton_or_nontrivial ι with hι | hι
  · obtain ⟨i,hi⟩ := positive_entry (ha.symm ▸ hp : 0 < ∑ i, a i)
    obtain ⟨k,hk⟩ := positive_entry (hb.symm ▸ hp : 0 < ∑ i, b i)
    have : k = i := Subsingleton.elim _ _
    subst k
    have : Nonempty ι := ⟨i⟩
    have h' : 2 * mass (a+b) s <
        (∑ j ∈ piAntidiag univ s, weight 0 (j+a)) + ∑ j ∈ piAntidiag univ s, weight 0 (j+b) := by
      rw [mass, mul_sum, ← sum_add_distrib]
      exact sum_lt_sum_of_nonempty (compositions_nonempty s)
        fun j _ => weight_shift_lt a b j hi hk
    linarith [shift_le ha s,shift_le hb s]
  · linarith [shift_lt ha hp s,shift_le hb s]

#print axioms imbalance_strict
end KiwiLean.R552.Profile
