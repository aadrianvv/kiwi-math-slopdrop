import RootTreeTermination

open scoped BigOperators
namespace KiwiP3a

variable {M I : Type*} [Monoid M] [Fintype I]

/-- Rational finite evaluation of the divisor equation, truncating at zero. -/
noncomputable def divisorEval (r : M → M) (w : I → ℕ)
    (ord : M → ℚ) (m : ℕ) : ℕ → M → ℚ
  | 0, _ => 0
  | d + 1, x =>
      (ord (r x) - ∑ i, divisorEval r w ord m d ((r x) ^ w i)) / m

/-- Admissible states at a depth are independent of choices of radicals.
The scaled numerator controls the rational exponent at that depth. -/
def Admissible (a : M) (k depth : ℕ) (x : M) : Prop :=
  ∃ n : ℕ, x ^ (k ^ depth) = a ^ n ∧
    1 + (depth : ℚ) / k ≤ (n : ℚ) / (k : ℚ) ^ depth

theorem admissible_zero (a : M) (k : ℕ) : Admissible a k 0 a := by
  exact ⟨1, by simp, by simp⟩

theorem admissible_step {a x y : M} {k d w : ℕ} (hk : 0 < k) (hw : k < w)
    (hxy : y ^ k = x) (had : Admissible a k d x) :
    Admissible a k (d + 1) (y ^ w) := by
  obtain ⟨n, he, hn⟩ := had
  refine ⟨n*w, ?_, ?_⟩
  · rw [← pow_mul, pow_succ' k d, ← mul_assoc, mul_comm w k, mul_assoc, pow_mul,
      hxy, mul_comm w _, pow_mul, he, ← pow_mul]
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  rw [Nat.cast_mul, Nat.cast_succ, pow_succ, mul_div_mul_comm]
  have hfactor : 1 + 1 / (k : ℚ) ≤ (w : ℚ) / k := by
    apply (le_div_iff₀ hkq).2
    have hwl : (k : ℚ) + 1 ≤ w := by exact_mod_cast hw
    calc
      (1 + 1 / (k : ℚ)) * k = k + 1 := by field_simp
      _ ≤ w := hwl
  have hmul := mul_le_mul hn hfactor (by positivity : 0 ≤ 1 + (1 : ℚ) / k)
    (by positivity : 0 ≤ (n : ℚ) / (k : ℚ)^d)
  have hstep : 1 + ((d : ℚ) + 1) / k ≤
      (1 + (d : ℚ) / k) * (1 + 1 / k) := by
    rw [add_div, add_mul, one_mul, mul_add, mul_one]
    have hn' : 0 ≤ ((d : ℚ) / k) * (1 / k) := by positivity
    linarith
  exact hstep.trans hmul

/-- Uniform cutoff over all admissible states, including finite paths whose
next roots have not been chosen. -/
theorem admissible_cutoff {a : M} (ha : Function.Injective (fun n : ℕ => a ^ n))
    (S : Finset M) {k : ℕ} (hk : 0 < k) :
    ∃ J : ℕ, ∀ {d : ℕ} {x y : M}, J ≤ d → Admissible a k d x → y ^ k = x → y ∉ S := by
  obtain ⟨B,hB⟩ := finite_radical_exponent_bound ha S
  obtain ⟨J,hJ⟩ := exists_nat_gt ((k : ℚ)^2 * B)
  refine ⟨J, ?_⟩
  intro d x y hd had hxy hm
  obtain ⟨n, hn, hrat⟩ := had
  have hy : y ^ (k ^ (d + 1)) = a ^ n := by rw [pow_succ', pow_mul, hxy, hn]
  have hup := hB _ hm _ _ (pow_pos hk _) hy
  push_cast at hup
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have hmid : 1 + (d : ℚ) / k ≤ B * k := by
    apply hrat.trans
    apply (div_le_iff₀ hkq).mp
    rwa [div_div, ← pow_succ]
  have hlast := (div_le_iff₀ hkq).mp (show (d : ℚ) / k ≤ B * k by linarith)
  have hdq : (J : ℚ) ≤ d := by exact_mod_cast hd
  have he : B * (k : ℚ) * k = (k : ℚ)^2 * B := by ring
  linarith

/-- Any nonnegative solution of the divisor equation on the admissible states
is calculated by a finite recursion of uniform depth. -/
theorem divisorEval_eq_of_nonneg_at_cutoff {a : M}
    (S : Finset M) {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (r : M → M) (w : I → ℕ) (ord μ : M → ℚ)
    (hw : ∀ i, k < w i) (hr : ∀ x, (r x) ^ k = x)
    (hord : ∀ y, y ∉ S → ord y = 0)
    (hnn : ∀ x, 0 ≤ μ x)
    (heq : ∀ d x, Admissible a k d x →
      (m : ℚ) * μ x + ∑ i, μ ((r x) ^ w i) = ord (r x)) :
    ∀ {J : ℕ}, (∀ {d : ℕ} {x y : M}, J ≤ d → Admissible a k d x → y ^ k = x → y ∉ S) →
    ∀ j, J ≤ j → divisorEval r w ord m j a = μ a := by
  intro J hJ
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  have aux : ∀ l d : ℕ, J ≤ d + l → ∀ x, Admissible a k d x →
      divisorEval r w ord m l x = μ x := by
    intro l
    induction l with
    | zero =>
      intro d hd x hx
      simp only [divisorEval]
      have h := heq d x hx
      rw [hord _ (hJ (by simpa using hd) hx (hr x))] at h
      have hsum : 0 ≤ ∑ i, μ ((r x) ^ w i) :=
        Finset.sum_nonneg fun i _ => hnn _
      by_contra hn
      have hpos : 0 < μ x := lt_of_le_of_ne (hnn x) hn
      linarith [mul_pos hmQ hpos]
    | succ l ih =>
      intro d hd x hx
      simp only [divisorEval]
      have hsum : (∑ i, divisorEval r w ord m l ((r x) ^ w i)) =
          ∑ i, μ ((r x) ^ w i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact ih (d + 1) (by omega) _ (admissible_step hk (hw i) (hr x) hx)
      have h := heq d x hx
      rw [hsum]
      apply (div_eq_iff hmQ.ne').2
      linarith
  exact fun j hj => aux j 0 (by simpa using hj) a (admissible_zero a k)

#print axioms divisorEval_eq_of_nonneg_at_cutoff
end KiwiP3a
