import FiniteMultiplicityRecursion
namespace KiwiP3a
open scoped BigOperators

variable {M N I : Type*} [Monoid M] [Monoid N] [Fintype I]

/-- Every embedding that transports chosen roots and numerator orders
transports the entire finite divisor calculation. -/
theorem divisorEval_map (f : M →* N) (r : M → M) (s : N → N) (w : I → ℕ)
    (ordM : M → ℚ) (ordN : N → ℚ) (mr : ℕ)
    (hr : ∀ x, s (f x) = f (r x)) (ho : ∀ x, ordN (f x) = ordM x) :
    ∀ d x, divisorEval s w ordN mr d (f x) = divisorEval r w ordM mr d x := by
  intro d
  induction d with
  | zero => intro; rfl
  | succ d ih =>
    intro x
    simp only [divisorEval, hr, ho, ← map_pow, ih]

/-- A nonzero truncated output witnesses a polynomial-root sample at finite depth.
The power relation is useful for proving integrality of the anchor reciprocal. -/
theorem divisorEval_nonzero_witness {k mr : ℕ} (hk : 0 < k)
    (r : M → M) (hr : ∀ x, (r x)^k = x) (w : I → ℕ) (hw : ∀ i, k < w i)
    (ord : M → ℚ) :
    ∀ d x, divisorEval r w ord mr d x ≠ 0 →
      ∃ (y : M) (b c : ℕ), 0 < b ∧ 0 < c ∧ y ^ b = x ^ c ∧ ord y ≠ 0 := by
  intro d
  induction d with
  | zero => intro x h; exact (h rfl).elim
  | succ d ih =>
    intro x hx
    by_cases hz : ord (r x) = 0
    · have hnot : ¬ ∀ i, divisorEval r w ord mr d ((r x)^w i) = 0 := by
        intro he
        exact hx (by simp [divisorEval, hz, he])
      obtain ⟨i,hi⟩ := not_forall.mp hnot
      obtain ⟨y,b,c,hb,hc,he,hy⟩ := ih _ hi
      have hw0 : 0 < w i := hk.trans (hw i)
      refine ⟨y,b*k,w i*c,mul_pos hb hk,mul_pos hw0 hc,?_,hy⟩
      rw [pow_mul, he, ← pow_mul, ← pow_mul, show w i * (c * k) = k * (w i * c) by ac_rfl, pow_mul, hr]
    · exact ⟨r x,k,1,hk,Nat.one_pos,by rw [hr,pow_one],hz⟩

/-- The rational recursion stabilizes outside the disk as well. Unlike the
identification with analytic orders, this step needs no sign hypothesis. -/
theorem divisorEval_stable {a : M} (ha : Function.Injective (fun n : ℕ => a ^ n))
    (S : Finset M) {k m : ℕ} (hk : 0 < k)
    (r : M → M) (w : I → ℕ) (ord : M → ℚ)
    (hw : ∀ i, k < w i) (hr : ∀ x, (r x)^k = x)
    (hord : ∀ y, y ∉ S → ord y = 0) :
    ∃ B : ℕ, ∀ j ≥ B, divisorEval r w ord m j a = divisorEval r w ord m B a := by
  obtain ⟨B,hB⟩ := admissible_cutoff ha S hk
  have hz : ∀ l d : ℕ, B ≤ d → ∀ x, Admissible a k d x →
      divisorEval r w ord m l x = 0 := by
    intro l
    induction l with
    | zero => intro; intros; rfl
    | succ l ih =>
      intro d hd x hx
      simp only [divisorEval, hord _ (hB hd hx (hr x))]
      have hzsum : (∑ i, divisorEval r w ord m l ((r x)^w i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact ih (d+1) (by omega) _ (admissible_step hk (hw i) (hr x) hx)
      simp [hzsum]
  have hs : ∀ l d : ℕ, B ≤ d+l → ∀ x, Admissible a k d x → ∀ u : ℕ,
      divisorEval r w ord m (l+u) x = divisorEval r w ord m l x := by
    intro l
    induction l with
    | zero =>
      intro d hd x hx u
      rw [Nat.zero_add]
      exact hz u d (by omega) x hx
    | succ l ih =>
      intro d hd x hx u
      rw [show l+1+u = (l+u)+1 by omega]
      simp only [divisorEval]
      have hsum : (∑ i, divisorEval r w ord m (l+u) ((r x)^w i)) =
          ∑ i, divisorEval r w ord m l ((r x)^w i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact ih (d+1) (by omega) _ (admissible_step hk (hw i) (hr x) hx) u
      rw [hsum]
  refine ⟨B, fun j hj => ?_⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hj
  exact hs B 0 (by simp) a (admissible_zero a k) u

#print axioms divisorEval_stable
#print axioms divisorEval_map
#print axioms divisorEval_nonzero_witness
end KiwiP3a
