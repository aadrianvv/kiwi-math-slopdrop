module

public import KiwiLean.Wave16_2Criterion
public import KiwiLean.Wave16_2Finite
public import KiwiLean.Wave16_2Jones
public import KiwiLean.Wave16_2Projective
public import KiwiLean.Wave16_2ProjectiveBasis

/-! The odd boundary reads the actual positional test, with the full-cycle
classification isolated as a single theorem premise. -/

@[expose] public section
namespace KiwiLean.Wave16_2

/-- The coprime odd-boundary parameters in the two exceptional degrees. -/
theorem exceptional_boundary_parameters {n m k : ℕ} (hex : n = 11 ∨ n = 23)
    (hk : 2 ≤ k) (hkm : k < m) (ht : m + k + 1 = n)
    (hc : Nat.Coprime (n - m) (n - k)) :
    (n = 11 ∧ n - m = 5) ∨ (n = 23 ∧ n - m = 5) ∨
      (n = 23 ∧ n - m = 7) ∨ (n = 23 ∧ n - m = 11) := by
  have hn : Odd n := by rcases hex with rfl | rfl <;> decide
  obtain ⟨j, hj⟩ := odd_boundary_short_even hn ht hc
  let a := n - m
  let b := n - k
  have ha : a = k + 1 := by dsimp [a]; omega
  have hlt : a < b := by dsimp [a, b]; omega
  have hab : a + b = n + 1 := by dsimp [a, b]; omega
  have hcop : a.Coprime b := hc
  change (n = 11 ∧ a = 5) ∨ (n = 23 ∧ a = 5) ∨
    (n = 23 ∧ a = 7) ∨ (n = 23 ∧ a = 11)
  rcases hex with h11 | h23
  · have h3 : a ≠ 3 := by
      intro he
      have hb : b = 9 := by omega
      exact (by decide : ¬Nat.Coprime 3 9) (he ▸ hb ▸ hcop)
    exact Or.inl ⟨h11, by omega⟩
  · have h3 : a ≠ 3 := by
      intro he
      have hb : b = 21 := by omega
      exact (by decide : ¬Nat.Coprime 3 21) (he ▸ hb ▸ hcop)
    have h9 : a ≠ 9 := by
      intro he
      have hb : b = 15 := by omega
      exact (by decide : ¬Nat.Coprime 9 15) (he ▸ hb ▸ hcop)
    exact Or.inr (by omega)

/-- On the exceptional degrees every admissible odd-boundary instance generates. -/
theorem exceptional_odd_boundary_top {n m k : ℕ} (hex : n = 11 ∨ n = 23)
    (hk : 2 ≤ k) (hkm : k < m) (ht : m + k + 1 = n)
    (hc : Nat.Coprime (n - m) (n - k)) : group n m k = ⊤ := by
  have h := exceptional_groups (exceptional_boundary_parameters hex hk hkm ht hc)
  have hm : n - (n - m) = m := by omega
  have hk' : n - m - 1 = k := by omega
  simpa only [hm, hk'] using h

/-- The complete odd-boundary equivalence, with the projective bound as a
separate premise for independent replay. -/
theorem odd_boundary_top_iff_positionTest_of_bound
    (jones : JonesFullCycleClassification) (projectiveBound : ProjectiveFixedPointBound)
    {n m k : ℕ} [NeZero n] (hk : 2 ≤ k) (hkm : k < m) (ht : m + k + 1 = n)
    (hn : Odd n) (hc : Nat.Coprime (n - m) (n - k))
    (hcy : (comm n m k).IsCycleOn Set.univ) :
    group n m k = ⊤ ↔ oddGenerator n m k ∧ positionTest hcy := by
  have hmn : m < n := by omega
  have hpos := positionTest_iff_preprimitive hcy (boundary_comm_reflection hk hkm ht)
  constructor
  · intro htop
    have halt : alternatingGroup (Fin n) ≤ group n m k := htop ▸ le_top
    exact ⟨(top_iff_oddGenerator_of_alt hk hkm hmn halt).mp htop,
      hpos.mpr (preprimitive_of_top htop)⟩
  · rintro ⟨hodd, htest⟩
    rcases odd_boundary_contains_alt_or_exception jones projectiveBound hn
      (odd_boundary_short_even hn ht hc) hk ht hkm (hpos.mp htest)
      ⟨comm n m k, comm_mem n m k, hcy⟩ with halt | hex
    · exact (top_iff_oddGenerator_of_alt hk hkm hmn halt).mpr hodd
    · exact exceptional_odd_boundary_top hex hk hkm ht hc

/-- A nonidentity semilinear projective map fixes at most half the points,
rounded up. The identity field automorphism is the linear case. -/
theorem projectiveFixedPointBound : ProjectiveFixedPointBound := by
  intro K _ _ d _ σ f hf hne
  by_cases hσ : σ = RingEquiv.refl K
  · exact projective_semilinear_fixed_bound_of_refl σ hσ f hf hne
  · obtain ⟨t, ht⟩ : ∃ t : K, σ t ≠ t := by
      by_contra! h
      exact hσ (RingEquiv.ext h)
    exact semilinear_projective_bound σ ht f hf

/-- The odd-boundary branch of the published test. Its only external theorem
premise is Jones's classification of primitive groups containing a full cycle. -/
theorem odd_boundary_top_iff_positionTest (jones : JonesFullCycleClassification)
    {n m k : ℕ} [NeZero n] (hk : 2 ≤ k) (hkm : k < m) (ht : m + k + 1 = n)
    (hn : Odd n) (hc : Nat.Coprime (n - m) (n - k))
    (hcy : (comm n m k).IsCycleOn Set.univ) :
    group n m k = ⊤ ↔ oddGenerator n m k ∧ positionTest hcy :=
  odd_boundary_top_iff_positionTest_of_bound jones projectiveFixedPointBound hk hkm ht hn hc hcy

#print axioms exceptional_boundary_parameters
#print axioms exceptional_odd_boundary_top
#print axioms projectiveFixedPointBound
#print axioms odd_boundary_top_iff_positionTest

end KiwiLean.Wave16_2
