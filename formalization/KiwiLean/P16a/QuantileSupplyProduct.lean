module

public import KiwiLean.P16a.QuantileSupplyWeight

/-! Complete each small squarefree product by a prime outside the pool. -/
@[expose] public section
namespace KiwiLean.P16a.Quantile
open Finset Filter Real
noncomputable section

variable {P S : Finset ℕ} {n k : ℕ}

private def extra (n : ℕ) (P S : Finset ℕ) :=
  Nat.primesLE ⌊(n:ℝ) / base S⌋₊ \ P

private def complete (n : ℕ) (P S : Finset ℕ) :=
  (extra n P S).image (fun q => q * base S)

private lemma base_pos (hp : ∀ p ∈ P, p.Prime) (hs : S ⊆ P) : 0 < base S :=
  prod_pos fun p h => (hp p (hs h)).pos

private lemma recover (hp : ∀ p ∈ P, p.Prime) (hs : S ⊆ P)
    {q : ℕ} (hq : q ∈ extra n P S) :
    (q * base S).primeFactors = insert q S := by
  have hq' := Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1
  rw [Nat.primeFactors_mul hq'.ne_zero (base_pos hp hs).ne', hq'.primeFactors,
    base, primeFactors_pool_prod (fun p h => hp p (hs h)), singleton_union]

private lemma factors (hp : ∀ p ∈ P, p.Prime) (hs : S ⊆ P)
    {x : ℕ} (hx : x ∈ complete n P S) : x.primeFactors ∩ P = S := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
  rw [recover hp hs hq]
  ext p
  simp only [mem_inter, mem_insert]
  refine ⟨fun h => h.1.resolve_left fun he => (mem_sdiff.mp hq).2 (he ▸ h.2),
    fun h => ⟨Or.inr h,hs h⟩⟩

private lemma count_completion (hp : ∀ p ∈ P, p.Prime) (k : ℕ) (n : ℕ) :
    ∑ S ∈ P.powersetCard k, (extra n P S).card ≤
    #{x ∈ Icc 1 n | x.primeFactors.card = k+1} := by
  have hd : (P.powersetCard k : Set (Finset ℕ)).PairwiseDisjoint (complete n P) := by
    intro S hS T hT h
    exact disjoint_left.mpr fun x hx hx' => h
      ((factors hp (mem_powersetCard.mp hS).1 hx).symm.trans
        (factors hp (mem_powersetCard.mp hT).1 hx'))
  calc
    _ = ((P.powersetCard k).biUnion (complete n P)).card := by
      rw [card_biUnion hd]
      refine sum_congr rfl fun S hS => ?_
      exact (card_image_of_injective _ fun _ _ h =>
        Nat.eq_of_mul_eq_mul_right (base_pos hp (mem_powersetCard.mp hS).1) h).symm
    _ ≤ _ := by
      apply card_le_card
      refine biUnion_subset.mpr fun S hS x hx => ?_
      obtain ⟨hs,hk⟩ := mem_powersetCard.mp hS
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hq).1
      have hb := base_pos hp hs
      have hqn := (Nat.cast_le (α := ℝ) |>.mpr hle).trans (Nat.floor_le (by positivity))
      have hxn : q * base S ≤ n := by
        exact_mod_cast (le_div_iff₀ (by positivity : 0 < (base S:ℝ))).mp hqn
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp'.pos hb,hxn⟩, ?_⟩
      rw [recover hp hs hq,card_insert_of_notMem (fun h => (mem_sdiff.mp hq).2 (hs h)),hk]

private lemma extra_count (hn : 1 < (n:ℝ)) (hb : 1 ≤ (base S:ℝ))
    (h8 : 8 ≤ (n:ℝ) / base S)
    (hsmall : P.card * log n ≤ ((n:ℝ) / base S) * (log 2 / 8)) :
    ((n:ℝ) * (log 2 / 8) / log n) * weight S ≤ ((extra n P S).card:ℝ) := by
  have hn' := log_pos hn
  have hb' : 0 < (base S:ℝ) := by linarith
  have h := primeCounting_mul_log_lower h8
  have hπ : (Nat.primesLE ⌊(n:ℝ)/base S⌋₊).card ≤ (extra n P S).card + P.card := card_le_card_sdiff_add_card
  rw [Nat.primesLE_card_eq_primeCounting] at hπ
  have hv : 0 < (n:ℝ) / base S := by linarith
  have hh := h.trans (mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr hπ)
    (log_le_log hv (div_le_self (by positivity) hb))
    (log_nonneg (by linarith)) (by positivity))
  rw [Nat.cast_add] at hh
  apply (mul_le_mul_iff_left₀ hn').mp
  have he : (n:ℝ) * (log 2 / 8) / log n * weight S * log n =
      ((n:ℝ)/base S) * (log 2 / 8) := by
    unfold weight
    field_simp
  rw [he]

  linarith

/-- The weighted sum of small products gives a lower bound for
the number of completions by one further prime. -/
theorem supply_from_weight (hn : 1 < (n:ℝ)) (hp : ∀ p ∈ P, p.Prime)
    (hsmall : ∀ S ∈ P.powersetCard k, 8 ≤ (n:ℝ) / base S ∧
      P.card * log n ≤ ((n:ℝ) / base S) * (log 2 / 8)) :
    (n:ℝ) * (log 2 / 8) / log n * (∑ S ∈ P.powersetCard k, weight S) ≤
      (#{x ∈ Icc 1 n | x.primeFactors.card = k+1} : ℝ) := by
  rw [mul_sum]
  refine le_trans ?_ (Nat.cast_le.mpr (count_completion hp k n))
  rw [Nat.cast_sum]
  refine sum_le_sum fun S hS => extra_count hn ?_ (hsmall S hS).1 (hsmall S hS).2
  exact_mod_cast (show 1 ≤ base S from base_pos hp (mem_powersetCard.mp hS).1)

theorem finite_supply {a : ℝ} (ha : 0 < a) (hn : 1 < (n:ℝ))
    (hp : ∀ p ∈ P, p.Prime) (hw : ∀ p ∈ P, (p:ℝ)⁻¹ ≤ a)
    (ht : 2 * k * a ≤ ∑ p ∈ P, (p:ℝ)⁻¹)
    (hsmall : ∀ S ∈ P.powersetCard k, 8 ≤ (n:ℝ) / base S ∧
      P.card * log n ≤ ((n:ℝ) / base S) * (log 2 / 8)) :
    (n:ℝ) * (log 2 / 8) / log n * a^k ≤
      (#{x ∈ Icc 1 n | x.primeFactors.card = k+1} : ℝ) := by
  have := log_pos hn
  have := log_pos (show (1:ℝ) < 2 by norm_num)
  refine (mul_le_mul_of_nonneg_left (weight_lower ha hw ht) (by positivity :
    0 ≤ (n:ℝ) * (log 2 / 8) / log n)).trans (supply_from_weight hn hp hsmall)

end
end KiwiLean.P16a.Quantile
