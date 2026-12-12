import PrimePowerResidueCover
import KiwiLean.P3aExcess
namespace KiwiLean.P3a
open scoped BigOperators Classical

/-- Keeping only the support of a weighted cover preserves coverage and eventual uniqueness. -/
theorem weighted_cover_support (B : Finset ℕ) (g : ℕ → ℕ) (N : ℕ)
    (hcover : ∀ t, 0 < ∑ k ∈ B, if k ≤ t then g (t-k) else 0)
    (hunique : ∀ t ≥ N, (∑ k ∈ B, if k ≤ t then g (t-k) else 0) = 1) :
    FiniteExcessCover B {t | 0 < g t} := by
  classical
  constructor
  · intro t
    have H : ∃ k ∈ B, 0 < (if k ≤ t then g (t-k) else 0) := by
      by_contra! h
      have hh : (∑ k ∈ B, if k ≤ t then g (t-k) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => Nat.eq_zero_of_le_zero (h k hk)
      exact (hcover t).ne' hh
    obtain ⟨k,hk,hpos⟩ := H
    have hkt : k ≤ t := by
      by_contra ht
      simp [ht] at hpos
    exact ⟨⟨k, hk, hkt, by simpa [hkt] using hpos⟩⟩
  · refine ⟨N,?_⟩
    intro t ht
    constructor
    intro x y
    by_contra hne
    have hxy : x.val ≠ y.val := fun h => hne (Subtype.ext h)
    let W (k : ℕ) : ℕ := if k ≤ t then g (t-k) else 0
    have HX : 0 < W x.val := by simpa [W,x.property.2.1] using x.property.2.2
    have HY : 0 < W y.val := by simpa [W,y.property.2.1] using y.property.2.2
    have Hsub : ({x.val,y.val} : Finset ℕ) ⊆ B := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨x.property.1,y.property.1⟩
    have Hle := Finset.sum_le_sum_of_subset Hsub (f := W)
    rw [Finset.sum_pair hxy] at Hle
    change W x.val + W y.val ≤ (∑ k ∈ B, if k ≤ t then g (t-k) else 0) at Hle
    rw [hunique t ht] at Hle
    omega

#print axioms weighted_cover_support

/-- The arithmetic residue streams extracted from the actual count supply
genuine finite-excess covers of the original exponent set. -/
theorem prime_power_residue_support_cover {a p : ℕ} (a0 : 0 < a) (hp : p.Prime)
    (B : Finset ℕ) (D : Multiset ℕ) (G : ℕ → ℕ) (hG0 : G 0 = 0)
    (hG : ∀ j > 0, (∑ k ∈ B, G (j - a*k)) = 1 + D.count (p^j))
    (r : ℕ) (hr0 : 0 < r) (hr : r ≤ a) :
    FiniteExcessCover B {t | 0 < G (r+a*t)} := by
  let N := D.toFinset.sup id
  apply weighted_cover_support B (fun t => G (r+a*t)) N
  · intro t
    rw [prime_power_residue_cover B D G hG0 hG r hr0 hr t]
    omega
  · intro t ht
    rw [prime_power_residue_cover B D G hG0 hG r hr0 hr t]
    have hn : D.count (p^(r+a*t)) = 0 := by
      apply Multiset.count_eq_zero_of_notMem
      intro hm
      have hN : p^(r+a*t) ≤ N := Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hm)
      have hpow : r+a*t < p^(r+a*t) := Nat.lt_pow_self hp.one_lt
      have hmul := Nat.mul_le_mul_right t (show 1 ≤ a by omega)
      rw [one_mul] at hmul
      omega
    rw [hn]

#print axioms prime_power_residue_support_cover
end KiwiLean.P3a
