module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0689

noncomputable section

def generator (i : ℕ) : ℤ := ((i + 2).factorial : ℤ) - 1

def weight (i : ℕ) : ℝ := (i + 1 : ℝ)⁻¹

def weightedSum (c : ℕ →₀ ℤ) : ℤ :=
  c.sum fun i a => a * generator i

def representationCost (c : ℕ →₀ ℤ) : ℝ :=
  c.sum fun i a => weight i * |a|

def gleasonNorm (x : ℤ) : ℝ :=
  sInf {r : ℝ | ∃ c : ℕ →₀ ℤ, weightedSum c = x ∧ representationCost c = r}

theorem generator_zero : generator 0 = 1 := by
  norm_num [generator]

theorem generator_sub_mul_generator_pred {i : ℕ} (hi : 1 ≤ i) :
    generator i - (i + 2 : ℕ) * generator (i - 1) = (i + 1 : ℕ) := by
  cases i with
  | zero => omega
  | succ j =>
    have hfact : (j + 1 + 2).factorial = (j + 3) * (j + 2).factorial := by
      rw [show j + 1 + 2 = (j + 2) + 1 by omega, Nat.factorial_succ]
    simp only [Nat.add_sub_cancel]
    rw [generator, generator, hfact]
    push_cast
    ring

theorem two_mul_add_three_le_factorial {k : ℕ} (hk : 1 ≤ k) :
    2 * k + 3 ≤ (k + 2).factorial := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.factorial_succ]
    calc
      2 * (k + 1) + 3 ≤ (k + 3) * (2 * k + 3) := by nlinarith
      _ ≤ (k + 3) * (k + 2).factorial := Nat.mul_le_mul_left _ ih

theorem two_mul_add_two_le_generator {k : ℕ} (hk : 1 ≤ k) :
    ((2 * k + 2 : ℕ) : ℤ) ≤ generator k := by
  have h := two_mul_add_three_le_factorial hk
  have h' : ((2 * k + 3 : ℕ) : ℤ) ≤ (((k + 2).factorial : ℕ) : ℤ) := by
    exact_mod_cast h
  dsimp [generator]
  omega

theorem representationCost_nonneg (c : ℕ →₀ ℤ) : 0 ≤ representationCost c := by
  apply Finsupp.sum_nonneg'
  intro i
  dsimp [weight]
  positivity

theorem weightedSum_single_zero (x : ℤ) : weightedSum (Finsupp.single 0 x) = x := by
  simp [weightedSum, generator_zero]

theorem gleasonNorm_le_of_weightedSum {x : ℤ} {c : ℕ →₀ ℤ}
    (hc : weightedSum c = x) : gleasonNorm x ≤ representationCost c := by
  unfold gleasonNorm
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨d, _, rfl⟩
    exact representationCost_nonneg d
  · exact ⟨c, hc, rfl⟩

theorem gleasonNorm_nonneg (x : ℤ) : 0 ≤ gleasonNorm x := by
  unfold gleasonNorm
  apply le_csInf
  · exact ⟨representationCost (Finsupp.single 0 x), Finsupp.single 0 x,
      weightedSum_single_zero x, rfl⟩
  · rintro r ⟨c, _, rfl⟩
    exact representationCost_nonneg c

def tripleCoeff (j k : ℕ) : ℕ →₀ ℤ :=
  Finsupp.single j 1 + Finsupp.single (j - 1) (-((j + 2 : ℕ) : ℤ)) +
    Finsupp.single k (-1)

theorem weightedSum_tripleCoeff (j k : ℕ) :
    weightedSum (tripleCoeff j k) =
      generator j - (j + 2 : ℕ) * generator (j - 1) - generator k := by
  simp only [tripleCoeff, weightedSum]
  rw [Finsupp.sum_add_index' (fun i => by simp) (fun i a b => by simp [add_mul])]
  rw [Finsupp.sum_add_index' (fun i => by simp) (fun i a b => by simp [add_mul])]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]
  push_cast
  ring

theorem support_tripleCoeff_subset (j k : ℕ) :
    (tripleCoeff j k).support ⊆ {j, j - 1, k} := by
  classical
  intro i hi
  rw [Finsupp.mem_support_iff] at hi
  by_cases hij : i = j
  · simp [hij]
  by_cases hip : i = j - 1
  · simp [hip]
  by_cases hik : i = k
  · simp [hik]
  have hzero : tripleCoeff j k i = 0 := by
    simp [tripleCoeff, hij, hip, hik]
  exact (hi hzero).elim

theorem representationCost_tripleCoeff {j k : ℕ} (hj : 1 ≤ j)
    (hjk : j ≠ k) (hpred : j - 1 ≠ k) :
    representationCost (tripleCoeff j k) =
      weight j + (j + 2 : ℕ) * weight (j - 1) + weight k := by
  classical
  unfold representationCost
  rw [Finsupp.sum_of_support_subset _ (support_tripleCoeff_subset j k) _
    (fun i _ => by simp)]
  have hjj : j ≠ j - 1 := by omega
  have habs : |(-2 + -(j : ℝ))| = ((j + 2 : ℕ) : ℝ) := by
    rw [show -2 + -(j : ℝ) = -((j + 2 : ℕ) : ℝ) by push_cast; ring, abs_neg,
      abs_of_nonneg (by positivity)]
  simp [tripleCoeff, Finsupp.single_apply, hjj, hjj.symm, hjk, hpred, hjk.symm,
    hpred.symm]
  rw [habs]
  push_cast
  ring

theorem exists_triple_parameters (x : ℤ) {k : ℕ} (hk : 1 ≤ k)
    (hxk : x.natAbs < k) :
    ∃ j : ℕ, 1 ≤ j ∧ k + 2 ≤ j ∧ ((j + 1 : ℕ) : ℤ) - generator k = x := by
  let z : ℤ := generator k + x - 1
  have hgen := two_mul_add_two_le_generator hk
  have hxk' : |x| < (k : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hxk
  have hxlower := (abs_lt.mp hxk').1
  have hz : 0 ≤ z := by
    dsimp [z]
    omega
  let j : ℕ := z.toNat
  have hj : (j : ℤ) = z := Int.toNat_of_nonneg hz
  dsimp [z] at hj
  refine ⟨j, by omega, by omega, ?_⟩
  push_cast
  omega

theorem weightedSum_tripleCoeff_eq {x : ℤ} {j k : ℕ} (hj : 1 ≤ j)
    (hx : ((j + 1 : ℕ) : ℤ) - generator k = x) :
    weightedSum (tripleCoeff j k) = x := by
  rw [weightedSum_tripleCoeff, generator_sub_mul_generator_pred hj]
  exact hx

theorem tripleCoeff_cost_le {j k : ℕ} (hk : 1 ≤ k) (hjk : k + 2 ≤ j) :
    weight j + (j + 2 : ℕ) * weight (j - 1) + weight k ≤
      1 + 4 / (k + 1 : ℝ) := by
  have hj : 1 ≤ j := by omega
  have hwj : weight j ≤ 1 / (k + 1 : ℝ) := by
    simp only [weight, one_div]
    gcongr
    exact_mod_cast (show k ≤ j by omega)
  have hmid : ((j + 2 : ℕ) : ℝ) * weight (j - 1) = 1 + 2 / (j : ℝ) := by
    dsimp [weight]
    rw [Nat.cast_sub hj]
    push_cast
    field_simp [show (j : ℝ) ≠ 0 by exact_mod_cast (show j ≠ 0 by omega)]
    ring
  have hfrac : 2 / (j : ℝ) ≤ 2 / (k + 1 : ℝ) := by
    gcongr
    exact_mod_cast (show k + 1 ≤ j by omega)
  have hwk : weight k = 1 / (k + 1 : ℝ) := by simp [weight, one_div]
  rw [hmid, hwk]
  calc
    weight j + (1 + 2 / (j : ℝ)) + 1 / (k + 1 : ℝ) ≤
        1 / (k + 1 : ℝ) + (1 + 2 / (k + 1 : ℝ)) + 1 / (k + 1 : ℝ) := by
      linarith
    _ = 1 + 4 / (k + 1 : ℝ) := by ring

theorem gleasonNorm_le_tripleCoeff {x : ℤ} {j k : ℕ} (hj : 1 ≤ j)
    (hjk : j ≠ k) (hpred : j - 1 ≠ k)
    (hx : ((j + 1 : ℕ) : ℤ) - generator k = x) :
    gleasonNorm x ≤ weight j + (j + 2 : ℕ) * weight (j - 1) + weight k := by
  rw [← representationCost_tripleCoeff hj hjk hpred]
  exact gleasonNorm_le_of_weightedSum (weightedSum_tripleCoeff_eq hj hx)

theorem gleasonNorm_le_one (x : ℤ) : gleasonNorm x ≤ 1 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / ε)
  let K : ℕ := max (x.natAbs + 1) (k + 1)
  have hK : 1 ≤ K := by dsimp [K]; omega
  have hxK : x.natAbs < K := by dsimp [K]; omega
  have hkK : k < K := by dsimp [K]; omega
  obtain ⟨j, hj, hKj, hx⟩ := exists_triple_parameters x hK hxK
  have hbound := gleasonNorm_le_tripleCoeff hj (by omega) (by omega) hx
  have hcost := tripleCoeff_cost_le hK hKj
  have hkKreal : (k : ℝ) < (K : ℝ) := by exact_mod_cast hkK
  have hKeps : 4 / ε < (K + 1 : ℝ) := by
    linarith
  have hsmall : 4 / (K + 1 : ℝ) ≤ ε := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < K + 1)).2
    have h := (div_lt_iff₀ hε).mp hKeps
    nlinarith
  linarith

end

end KiwiLean.S0689
