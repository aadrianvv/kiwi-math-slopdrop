import RootRecurrence
import FiniteMultiplicityRecursion
import Mathlib.Data.ENat.BigOperators

namespace KiwiLean.P3a
open KiwiP3a
open scoped BigOperators

theorem admissible_disk_point {a x : ℂ} {k d : ℕ} (hk : 0 < k)
    (ha : ‖a‖ < 1) (ha0 : a ≠ 0) (hx : Admissible a k d x) :
    ‖x‖ < 1 ∧ x ≠ 0 := by
  obtain ⟨n, he, hn⟩ := hx
  have hn0 : n ≠ 0 := by
    intro hz
    subst n
    simp at hn
    linarith [show (0 : ℚ) ≤ (d : ℚ) / k by positivity]
  have hex : ‖x‖ ^ (k ^ d) = ‖a‖ ^ n := by
    simpa only [norm_pow] using congrArg norm he
  constructor
  · by_contra! h
    linarith [one_le_pow₀ h (n := k^d), pow_lt_one₀ (norm_nonneg a) ha hn0]
  · intro h
    rw [h, zero_pow (pow_pos hk d).ne'] at he
    exact (pow_ne_zero n ha0) he.symm

/-- Inside the disk the nonzero nontorsion root order is given by the
finite polynomial-divisor recursion, uniformly for the choice of radicals. -/
theorem disk_order_eq_divisorEval {J : Type*} [Fintype J] {k m : ℕ}
    (hk : 0 < k) (hm : 0 < m) (w : J → ℕ) (hw : ∀ i, k < w i)
    (F : ℂ → ℂ) (Q : Polynomial ℂ) (hQ : Q ≠ 0)
    (hfinite : ∀ z, ‖z‖ < 1 → analyticOrderAt F z ≠ ⊤)
    (hrec : ∀ y, ‖y‖ < 1 → y ≠ 0 →
      (Q.rootMultiplicity y : ℕ∞) = (∑ _ : Fin m, analyticOrderAt F (y ^ k)) +
        ∑ i, analyticOrderAt F (y ^ w i))
    {a : ℂ} (ha : ‖a‖ < 1) (ha0 : a ≠ 0) :
    ∃ B : ℕ, ∀ (r : ℂ → ℂ), (∀ x, (r x)^k = x) → ∀ j ≥ B,
      divisorEval r w (fun z => Q.rootMultiplicity z) m j a =
        (analyticOrderAt F a).toNat := by
  classical
  have hpow : Function.Injective (fun n : ℕ => a ^ n) := by
    intro n p he
    have H := congrArg norm he
    simp only [norm_pow] at H
    exact pow_right_injective₀ (norm_pos_iff.mpr ha0) ha.ne H
  let S := Q.roots.toFinset
  let μ : ℂ → ℚ := fun z => (analyticOrderAt F z).toNat
  have hord : ∀ y, y ∉ S → (Q.rootMultiplicity y : ℚ) = 0 := by
    intro y hy
    rw [Polynomial.rootMultiplicity_eq_zero (fun he => hy
      (Multiset.mem_toFinset.mpr ((Q.mem_roots hQ).mpr he))), Nat.cast_zero]
  have hcut := admissible_cutoff hpow S hk
  obtain ⟨B,hB⟩ := hcut
  refine ⟨B, ?_⟩
  intro r hr j hj
  have hrel : ∀ d x, Admissible a k d x →
      (m : ℚ) * μ x + ∑ i, μ ((r x) ^ w i) = (Q.rootMultiplicity (r x) : ℚ) := by
    intro d x hx
    obtain ⟨hxball,hx0⟩ := admissible_disk_point hk ha ha0 hx
    have hry : ‖r x‖ < 1 := by
      by_contra! h
      have he := congrArg norm (hr x)
      rw [norm_pow] at he
      linarith [one_le_pow₀ h (n := k)]
    have hr0 : r x ≠ 0 := by
      intro he
      exact hx0 (by rw [← hr x, he, zero_pow hk.ne'])
    have H := congrArg ENat.toNat (hrec (r x) hry hr0)
    have hfinw (i : J) : analyticOrderAt F ((r x)^w i) ≠ ⊤ :=
      hfinite _ (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hry (by have := hw i; omega))
    have fin1 : (∑ _ : Fin m, analyticOrderAt F (r x ^ k)) ≠ ⊤ :=
      ENat.sum_ne_top.mpr (by simpa only [hr x] using (fun _ _ => hfinite x hxball :
        ∀ i ∈ (Finset.univ : Finset (Fin m)), analyticOrderAt F x ≠ ⊤))
    have fin2 : (∑ i, analyticOrderAt F ((r x)^w i)) ≠ ⊤ :=
      ENat.sum_ne_top.mpr (fun i _ => hfinw i)
    rw [ENat.toNat_add fin1 fin2,
      ENat.toNat_sum (fun _ _ => by simpa only [hr x] using hfinite x hxball),
      ENat.toNat_sum (fun i _ => hfinw i)] at H
    simp only [ENat.toNat_natCast, hr x, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at H
    dsimp [μ]
    exact_mod_cast H.symm
  exact divisorEval_eq_of_nonneg_at_cutoff S hk hm r w _ μ hw hr hord
    (by intro; positivity) hrel hB j hj

#print axioms disk_order_eq_divisorEval
end KiwiLean.P3a
