module

public import KiwiLean.SpeyerP2bcSupport.P2bMultiplicativeFlags
public import KiwiLean.SpeyerP2bcSupport.P2bChamberPairScalar

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid
open scoped Classical BigOperators

theorem scalar_comparison_from_pair_mass {P X K : Type*} [Fintype P] [DecidableEq P]
    [Fintype X] [Field K]
    (D W Z : P → K) (l r : X → P → K) (w : X → K)
    (pair : ∀ i j, (∑ x, w x * l x i * r x j) = if i=j then 1/D i else 0) :
    (∑ i, W i * Z i / D i) =
      ∑ x, w x * (∑ i, W i * l x i) * (∑ j, Z j * r x j) := by
  rw [← factor_two_flags]
  refine Eq.symm ?_
  calc
    _ = ∑ i, ∑ j, W i * Z j * (∑ x, w x * l x i * r x j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    _ = _ := scalar_weighted_chamber_sum D W Z _ pair

variable {n : ℕ}

noncomputable def tiedInv (s : FinOrder (n+1)) (x : RealZeroSum n) (z : Fin (n+1) → ℝ) : ℝ :=
  if refinesPoint s x then (tiedRatioDenom s x z)⁻¹ else 0

/-- Converts the normalized scalar chamber-pair mass identities to the exact
quotient numerator, with the local terms expressed by missing tropical labels. -/
theorem multiplicative_tropical_comparison_of_pair_mass
    {X : Type*} [Fintype X] (M₁ M₂ : Matroid (Fin (n+1))) (h₁ : M₁.E=univ) (h₂ : M₂.E=univ)
    (z : Fin (n+1) → ℝ) (hz : Function.Injective z) (hn : ∀ i, z i≠0)
    (p q : X → RealZeroSum n) (w : X → ℝ) (u v : ℝ)
    (hp : ∀ x, ∃ s, refinesPoint s (p x))
    (hq : ∀ x, ∃ s, refinesPoint s (q x))
    (pair : ∀ s t : FinOrder (n+1), (∑ x, w x * tiedInv s (p x) z * tiedInv t (q x) z) =
      if s=t then 1/ratioPathDenom (List.ofFn (z ∘ s)) else 0) :
    (∑ s : FinOrder (n+1),
        localQuotientProduct (orderBasisFlag M₁ s) (z ∘ s) u *
        localQuotientProduct (orderBasisFlag M₂ s) (z ∘ s) v /
        ratioPathDenom (List.ofFn (z ∘ s))) =
    ∑ x, w x *
      (∏ i : Fin (n+1), if orderPointLabel M₁ (p x) i then 1 else 1+u*z i) *
      (∏ i : Fin (n+1), if orderPointLabel M₂ (q x) i then 1 else 1+v*z i) := by
  rw [scalar_comparison_from_pair_mass _ _ _ _ _ w pair]
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨s,hs⟩ := hp x
  obtain ⟨t,ht⟩ := hq x
  have E₁ := multiplicative_quotient_flag_matches_labels M₁ h₁ s (p x) hs z hz hn u
  have E₂ := multiplicative_quotient_flag_matches_labels M₂ h₂ t (q x) ht z hz hn v
  have E (M : Matroid (Fin (n+1))) (a : RealZeroSum n) (r : ℝ) :
      (∑ s : FinOrder (n+1), localQuotientProduct (orderBasisFlag M s) (z ∘ s) r * tiedInv s a z) =
      ∑ s : FinOrder (n+1), if refinesPoint s a then
        localQuotientProduct (orderBasisFlag M s) (z ∘ s) r / tiedRatioDenom s a z else 0 := by
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : refinesPoint s a <;> simp [h,tiedInv,div_eq_mul_inv]
  rw [E M₁ (p x) u,E M₂ (q x) v,E₁,E₂]

#print axioms multiplicative_tropical_comparison_of_pair_mass
end KiwiLean.Speyer.Structure.Cells
