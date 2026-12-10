module

public import KiwiLean.Wave16_2Bulk
public import KiwiLean.Wave16_2Excluded
public import KiwiLean.Wave16_2Small
public import KiwiLean.Wave16_2Track
public import KiwiLean.Wave16_2Two
public import KiwiLean.Wave16_2Zero

/-! Closing overlap at least two with the explicit bulk cycles, the
finite checks, and Jones's three-fixed-points corollary. -/

@[expose] public section
namespace KiwiLean.Wave16_2

open Equiv MulAction

/-- Jones, Corollary 1.3 (arXiv:1209.5169), in the case of a single cycle
with at least three fixed points. The support condition counts moved points. -/
def JonesThreeFixed : Prop :=
  ∀ (n : ℕ) (G : Subgroup (Perm (Fin n))), IsPreprimitive G (Fin n) →
    ∀ p ∈ G, p.IsCycle → p.support.card+3 ≤ n → alternatingGroup (Fin n) ≤ G

private theorem odd_gaps_of_coprime_even_sum {a b : ℕ}
    (hc : Nat.Coprime a b) (he : ¬Odd (a+b)) : Odd a ∧ Odd b := by
  have hsum := Nat.not_odd_iff.mp he
  by_cases ha : Odd a
  · exact ⟨ha, Nat.odd_iff.mpr (by have hh := Nat.odd_iff.mp ha; omega)⟩
  · have h0 := Nat.not_odd_iff.mp ha
    have ha2 : 2 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr h0
    have hb2 : 2 ∣ b := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hg := Nat.dvd_gcd ha2 hb2
    rw [hc.gcd_eq_one] at hg
    exact False.elim (by omega)

/-- In every admissible bulk case with overlap at least two, the actual generated
group contains the alternating group, using Jones only for a primitive group
with the exhibited large-fixed-set cycle. -/
theorem bulk_at_least_two_alternating (J : JonesThreeFixed) {n m k : ℕ}
    (hk2 : 2 ≤ k) (hk : k < m) (hm : m < n) (hbulk : n+2 ≤ m+k)
    (hc : Nat.Coprime (n-m) (n-k)) (hParity : Odd n ∨ Odd (m+k-n)) :
    alternatingGroup (Fin n) ≤ group n m k := by
  let s := (n-m)+(n-k)
  let t := m+k-n
  have hst : s+t=n := by dsimp [s,t]; omega
  have hbulk' : n ≤ m+k := by omega
  have hbulkStrict : n < m+k := by omega
  by_cases ht2 : m+k=n+2
  · have ht : t=2 := by dsimp [t]; omega
    have hnOdd : Odd n := hParity.resolve_right (by change ¬Odd t; rw [ht]; decide)
    have hsOdd : Odd s := Nat.odd_iff.mpr (by
      have hn := Nat.odd_iff.mp hnOdd
      omega)
    by_cases hn9 : n < 9
    · rw [t2_small hk2 hk hm ht2 hnOdd hn9]
      exact le_top
    · have hp := bulk_primitive_odd_support hm hk hbulkStrict hc hsOdd
      obtain ⟨p,hpG,hpCycle,hpSupport⟩ :=
        overlap_two_fiveCycle (by omega) hm hk ht2 hnOdd hc
      exact J n (group n m k) hp p hpG hpCycle (by omega)
  · have ht3 : 3 ≤ t := by dsimp [t]; omega
    by_cases hsOdd : Odd s
    · have hp := bulk_primitive_odd_support hm hk hbulkStrict hc hsOdd
      obtain ⟨p,hpG,hpCycle,hpSupport⟩ := exists_bulk_prefix_cycle hm hk hbulk' hc hsOdd
      exact J n (group n m k) hp p hpG hpCycle (by change p.support.card=s at hpSupport; omega)
    · have ⟨ha,hb⟩ := odd_gaps_of_coprime_even_sum hc hsOdd
      have hse := Nat.not_odd_iff.mp hsOdd
      have hnt : Odd n ∧ Odd t := by
        rcases hParity with hn|ht
        · exact ⟨hn, Nat.odd_iff.mpr (by have hn' := Nat.odd_iff.mp hn; omega)⟩
        · exact ⟨Nat.odd_iff.mpr (by have ht' := Nat.odd_iff.mp ht; omega),ht⟩
      by_cases ha1 : n-m=1
      · exact penultimate_alternating hk2 hk hm ha1 hnt.1
      · have ha3 : 3 ≤ n-m := by have ha' := Nat.odd_iff.mp ha; omega
        have hsmall : 3 ≤ min (n-m) (m+k-n) := by change 3 ≤ min (n-m) t; omega
        have hp := bulk_primitive_two_tracks hk2 hm hk (by change s+3≤n; omega)
          hc ha3 ha hb hnt.1
        obtain ⟨p,hpG,hpCycle,hpSupport⟩ :=
          exists_bulk_odd_track_cycle hm hk hbulk' hc ha hb hnt.2 hsmall
        exact J n (group n m k) hp p hpG hpCycle (by
          change p.support.card = min (n-m) t+2 at hpSupport
          dsimp [s] at hst
          omega)

/-- The bulk classification for all overlaps at least two. Coprimality is the
separate necessary condition in the full classification. -/
theorem bulk_at_least_two_top_iff (J : JonesThreeFixed) {n m k : ℕ}
    (hk2 : 2 ≤ k) (hk : k < m) (hm : m < n) (hbulk : n+2 ≤ m+k)
    (hc : Nat.Coprime (n-m) (n-k)) :
    group n m k = ⊤ ↔ oddGenerator n m k ∧ (Odd n ∨ Odd (m+k-n)) := by
  constructor
  · intro htop
    have halt : alternatingGroup (Fin n) ≤ group n m k := by rw [htop]; exact le_top
    refine ⟨(top_iff_oddGenerator_of_alt hk2 hk hm halt).mp htop, ?_⟩
    by_contra h
    exact even_even_excluded hk2 hk hm hc (fun ho => h (.inl ho))
      (fun ho => h (.inr ho)) (by omega) htop
  · rintro ⟨hGen,hParity⟩
    exact (top_iff_oddGenerator_of_alt hk2 hk hm
      (bulk_at_least_two_alternating J hk2 hk hm hbulk hc hParity)).mpr hGen

#print axioms bulk_at_least_two_alternating
#print axioms bulk_at_least_two_top_iff

end KiwiLean.Wave16_2
