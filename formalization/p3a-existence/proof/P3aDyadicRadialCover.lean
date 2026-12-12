import WeightedCoverSupport
import P3aDyadicCoverList
import PrimePowerRadialIntegrality
import ResidueExcessSum

namespace KiwiLean.P3a
open scoped BigOperators Classical
open KiwiLean.FlagshipP3aOnset

theorem dyadic_mass_of_radial (D : Multiset ℕ) (G : ℕ→ℕ)
    (h0 : G 0=0)
    (hG : ∀ j>0,(∑ k ∈ dyadicExponents,G (j-(2:ℕ).factorization 2*k))=1+D.count (2^j)) :
    ∀ j, coverMass dyadicExponents (fun t => G (t+1)) j=1+D.count (2^(j+1)) := by
  intro j
  rw [←hG (j+1) (Nat.succ_pos j)]
  unfold coverMass
  apply Finset.sum_congr rfl
  intro k _
  have hp : (2:ℕ).factorization 2=1 := Nat.Prime.factorization_self Nat.prime_two
  rw [hp,one_mul]
  by_cases hk : k≤j
  · rw [ite_eq_left hk,show j+1-k=j-k+1 by omega]
  · rw [ite_eq_right hk, show j+1-k=0 by omega,h0]

theorem dyadic_radial_cover_of_budget (D : Multiset ℕ) (g : ℕ→ℕ) (N : ℕ)
    (hD : ∀ t≥N,D.count (2^(t+1))=0)
    (hg : ∀ t, coverMass dyadicExponents g t=1+D.count (2^(t+1)))
    (hbound : (∑ t ∈ Finset.range N,D.count (2^(t+1)))≤4) :
    BooleanCover (profileList N (fun t => D.count (2^(t+1)))) ∧
      2≤∑ t ∈ Finset.range N,D.count (2^(t+1)) := by
  have hp (t : ℕ) : 0 < coverMass dyadicExponents g t := by rw [hg]; omega
  have ht (t : ℕ) (h : N≤t) : coverMass dyadicExponents g t=1 := by rw [hg,hD t h]
  have hsp (t : ℕ) := coverMass_support_pos dyadicExponents g t (hp t)
  have hz : 0∈dyadicExponents := by decide
  have hM : ∀ i∈dyadicExponents, N+i≤N+5 := by
    intro i hi
    have H : i=0 ∨ i=1 ∨ i=5 := by simpa [dyadicExponents] using hi
    omega
  have hw := weighted_cover_exact_excess dyadicExponents hz g N (N+5) hsp ht hM
  have hcount (t : ℕ) : coverMass dyadicExponents g t-1=D.count (2^(t+1)) := by rw [hg]; omega
  have hsum : (∑ t ∈ Finset.range (N+5),D.count (2^(t+1))) =
      ∑ t ∈ Finset.range N,D.count (2^(t+1)) := by
    rw [Finset.sum_range_add]
    simp [hD]
  simp only [hcount,hsum,show dyadicExponents.card=3 by decide] at hw
  have he : IsCoverExcess dyadicExponents
        (∑ t ∈ Finset.range (N+5), (Nat.card (NatCoverRep dyadicExponents {j | 0 < g j} t)-1)) := by
    refine ⟨{j | 0 < g j}, N+5, (weighted_cover_support dyadicExponents g N hp ht).1, ?_,rfl⟩
    intro t ht'
    apply (Nat.card_eq_one_iff_unique.mp ?_).1
    rw [←coverMass_support_eq_card]
    have h := coverMass_support_le dyadicExponents g t
    rw [ht t (by omega)] at h
    have := hsp t
    omega
  have hmin := dyadic_excess_min he
  have hn : (∑ t ∈ Finset.range N,deletedCopies g t)=0 := by omega
  have hbool (t : ℕ) : g t≤1 := by
    by_cases h : t<N
    · have hle := Finset.single_le_sum (f := deletedCopies g) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr h)
      rw [hn] at hle
      change g t - supportCount g t ≤ 0 at hle
      have hs : supportCount g t≤1 := by unfold supportCount; split <;> omega
      omega
    · have H := ht t (by omega)
      rw [dyadic_mass] at H
      omega
  exact ⟨dyadic_cover_of_mass N hbool hg hD,by omega⟩

#print axioms dyadic_radial_cover_of_budget
end KiwiLean.P3a
