import KiwiLean.Wave19_1Lifting
import Mathlib.GroupTheory.Exponent

namespace KiwiLean.Wave19_1

/-- Positive denominators of the geometric triangulations in the ranked
Stapledon result. Setting `regular = true` requires a single coherent lifting. -/
def TriangulationDenominators (H : Type*) [Group H] [Fintype H]
    (regular : Bool) : Set ℕ :=
  {N | 0 < N ∧ ∃ K : Geometry.SimplicialComplex ℝ (PairSpace H),
    (regular = true → RegularByLifting K) ∧ K.faces.Finite ∧
      K.space = productSimplex H ∧
      (∀ s ∈ K.faces, ∀ g h : H, s.image (shiftPair g h) ∈ K.faces) ∧
      ∀ s ∈ K.faces, ∀ v ∈ s, (∀ i, ∃ z : ℤ, v.1 i = (z : ℝ)/N) ∧
        (∀ i, ∃ z : ℤ, v.2 i = (z : ℝ)/N)}

theorem mem_triangulationDenominators_iff (H : Type*) [Group H] [Fintype H]
    (regular : Bool) (N : ℕ) :
    N ∈ TriangulationDenominators H regular ↔ 0 < N ∧ Fintype.card H ∣ N := by
  change (0 < N ∧ ∃ K, _) ↔ _
  constructor
  · rintro ⟨hN,K,_,hK⟩
    exact ⟨hN,(ordinary_denominator_iff N hN).mp ⟨K,hK⟩⟩
  · rintro ⟨hN,hd⟩
    obtain ⟨K,hR,hK⟩ := (regular_denominator_iff N hN).mpr hd
    exact ⟨hN,K,fun _ => hR,hK⟩

theorem least_triangulationDenominator (H : Type*) [Group H] [Fintype H]
    (regular : Bool) : IsLeast (TriangulationDenominators H regular) (Fintype.card H) := by
  refine ⟨(mem_triangulationDenominators_iff H regular _).mpr ⟨Fintype.card_pos,dvd_rfl⟩,?_⟩
  intro N hN
  obtain ⟨hpos,hd⟩ := (mem_triangulationDenominators_iff H regular N).mp hN
  exact Nat.le_of_dvd hpos hd

abbrev ElementaryRegular (p r : ℕ) := Multiplicative (Fin r → ZMod p)

theorem elementaryRegular_card (p r : ℕ) [NeZero p] :
    Fintype.card (ElementaryRegular p r) = p^r := by
  rw [Fintype.card_congr (Multiplicative.toAdd : ElementaryRegular p r ≃ (Fin r → ZMod p))]
  simp

/-- The diagonal product action uses two independent factors; its group
exponent is p, not the least triangulation denominator p^r. -/
theorem elementaryRegular_exponent (p r : ℕ) (hr : 0 < r) :
    Monoid.exponent (ElementaryRegular p r × ElementaryRegular p r) = p := by
  let i : Fin r := ⟨0,hr⟩
  rw [Monoid.exponent_prod]
  change Nat.lcm _ _ = p
  rw [Nat.lcm_self]
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr
    intro g
    apply Multiplicative.toAdd.injective
    funext j
    change p • (Multiplicative.toAdd g j) = 0
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  · have hh := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
      (dvd_rfl : Monoid.exponent (ElementaryRegular p r) ∣ Monoid.exponent (ElementaryRegular p r))
      (Multiplicative.ofAdd (fun _ : Fin r => (1 : ZMod p)))
    have hz := congrFun (congrArg Multiplicative.toAdd hh) i
    change Monoid.exponent (ElementaryRegular p r) • (1 : ZMod p) = 0 at hz
    have hh0 : addOrderOf (1 : ZMod p) ∣ Monoid.exponent (ElementaryRegular p r) :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
    rwa [ZMod.addOrderOf_one] at hh0

theorem elementaryRegular_least (p r : ℕ) [NeZero p] (regular : Bool) :
    IsLeast (TriangulationDenominators (ElementaryRegular p r) regular) (p^r) := by
  rw [← elementaryRegular_card p r]
  exact least_triangulationDenominator _ regular

/-- For every proposed factor B there is an exponent-two example for which
every invariant triangulation needs denominator greater than B times the
group exponent. A regular triangulation still attains the exact minimum. -/
theorem stapledon_unbounded_denominator_ratio (B : ℕ) :
    ∃ r : ℕ, Monoid.exponent (ElementaryRegular 2 r × ElementaryRegular 2 r) = 2 ∧
      2^r ∈ TriangulationDenominators (ElementaryRegular 2 r) true ∧
      ∀ N ∈ TriangulationDenominators (ElementaryRegular 2 r) false, B * 2 < N := by
  let r := B + 1
  refine ⟨r,elementaryRegular_exponent 2 r (by omega),(elementaryRegular_least 2 r true).1,?_⟩
  intro N hN
  have hn := (elementaryRegular_least 2 r false).2 hN
  have hp := B.lt_two_pow_self
  have hrw : 2^r = 2^B * 2 := pow_succ _ _
  rw [hrw] at hn
  omega

#print axioms least_triangulationDenominator
#print axioms elementaryRegular_exponent
#print axioms stapledon_unbounded_denominator_ratio
end KiwiLean.Wave19_1
