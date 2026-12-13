module

public import KiwiLean.P16a.RandomCount
public import KiwiLean.P16a.Pool

/-! Sampling without replacement from a restricted family of supports. -/

@[expose] public section
namespace KiwiLean.P16a.Critical
open Finset
open scoped Nat.Prime

private lemma sparse_sum_bound {N m : ℕ} (hm : 0 < m) (L : ℕ) :
    (∑ s ∈ range (L+1), (N.choose s : ℝ) * m.choose (s+1) *
      (1 / (2 * ((N:ℝ)+1) * m))^(s+1)) < 1 := by
  have he (k : ℕ) : (∑ s ∈ range k, (1/2:ℝ)^(s+1)) + (1/2:ℝ)^k = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, pow_succ]
      linarith
  refine lt_of_le_of_lt (sum_le_sum (g := fun s => (1/2:ℝ)^(s+1)) ?_) ?_
  · intro s _
    have h₁ : (N.choose s:ℝ) ≤ ((N:ℝ)+1)^(s+1) := by
      exact_mod_cast (Nat.choose_le_pow N s).trans
        ((Nat.pow_le_pow_left (Nat.le_succ N) s).trans
          (Nat.pow_le_pow_right (Nat.succ_pos N) (Nat.le_succ s)))
    have h₂ : (m.choose (s+1):ℝ) ≤ (m:ℝ)^(s+1) := by exact_mod_cast Nat.choose_le_pow m (s+1)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity))
      (by positivity)).trans_eq ?_
    rw [← mul_pow,← mul_pow]
    congr 1
    field_simp
  linarith only [he (L+1), show 0 < (1/2:ℝ)^(L+1) by positivity]

variable {P : Finset ℕ} {X : Finset (Finset ℕ)} {n m t r L : ℕ}

/-- The factor r! comes from counting unordered supports inside a fixed S.
This remains valid for any restricted collection of admissible r-sets. -/
theorem sample_restricted (hm : 0 < m) (hX : m ≤ X.card)
    (hs : 2*((P.card:ℝ)+1)*m*(L:ℝ)^r ≤ (X.card:ℝ)*r.factorial) :
    ∃ T ∈ X.powersetCard m, ∀ S ⊆ P, S.card ≤ L → (T ∩ S.powersetCard r).card ≤ S.card := by
  let Ω := X.powersetCard m
  let E (s : ℕ) (S : Finset ℕ) := Ω.filter fun T => s+1 ≤ (T ∩ (X ∩ S.powersetCard r)).card
  let U (s : ℕ) := (P.powersetCard s).biUnion (E s)
  let p := 1 / (2*((P.card:ℝ)+1)*m)
  have hw : Ω.card = X.card.choose m := card_powersetCard _ _
  have hw₀ : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr (by rw [hw]; exact Nat.choose_pos hX)
  have hbound (s : ℕ) (hsl : s ≤ L) : ((U s).card : ℝ) ≤
      (P.card.choose s : ℝ) * ((Ω.card : ℝ) * m.choose (s+1) * p^(s+1)) := by
    rw [← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
    apply le_trans (b := ∑ S ∈ P.powersetCard s, ((E s S).card:ℝ))
    · exact_mod_cast (card_biUnion_le (s := P.powersetCard s) (t := E s))
    apply sum_le_sum
    intro S hS
    obtain ⟨_,hsc⟩ := mem_powersetCard.mp hS
    rw [hw]
    apply Random.sample_bound inter_subset_left (hm.trans_le hX)
    refine le_trans (Nat.cast_le.mpr (card_le_card inter_subset_right)) ?_
    rw [card_powersetCard,hsc]
    refine (Nat.choose_le_pow_div _ _).trans ?_
    unfold p
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hsl) r) (by positivity)).trans hs
  have hbad : ((range (L+1)).biUnion U).card < Ω.card := by
    apply (Nat.cast_lt (α := ℝ)).mp
    have he := mul_lt_mul_of_pos_left (sparse_sum_bound (N := P.card) hm L) hw₀
    rw [mul_one,mul_sum] at he
    refine lt_of_le_of_lt ?_ he
    apply le_trans (b := ∑ s ∈ range (L+1), ((U s).card:ℝ))
    · exact_mod_cast (card_biUnion_le (s := range (L+1)) (t := U))
    exact sum_le_sum fun s hs =>
      (hbound s (Nat.lt_succ_iff.mp (mem_range.mp hs))).trans_eq (by unfold p; ring)
  obtain ⟨T,ht,hgood⟩ := exists_mem_notMem_of_card_lt_card hbad
  refine ⟨T,ht,fun S hS hl => ?_⟩
  have hsub := (mem_powersetCard.mp ht).1
  by_contra! h
  apply hgood
  refine mem_biUnion.mpr ⟨S.card,mem_range.mpr (by omega),
    mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨hS,rfl⟩,mem_filter.mpr ⟨ht,?_⟩⟩⟩
  rwa [← inter_assoc, inter_eq_left.mpr hsub]

theorem restricted_lower (hP : P ⊆ Nat.primesLE n) (hX : X ⊆ P.powersetCard r)
    (hprod : ∀ A ∈ X, (∏ p ∈ A, p) ≤ n) (hm : P.card + t ≤ X.card) (ht : 0 < t)
    (hs : 2*((P.card:ℝ)+1)*(P.card+t:ℕ)*(L:ℝ)^r ≤ (X.card:ℝ)*r.factorial) :
    L + 1 ≤ f (π n+t) n := by
  obtain ⟨T,hT,hsmall⟩ := sample_restricted (by omega : 0 < P.card + t) hm hs
  obtain ⟨htx,hcard⟩ := mem_powersetCard.mp hT
  let e := (equivFinOfCardEq hcard).symm
  let A (i : Fin (P.card+t)) := (e i).val
  have hi : Function.Injective A := fun _ _ he => e.injective (Subtype.ext he)
  have he (i : Fin (P.card+t)) := mem_powersetCard.mp (hX (htx (e i).property))
  refine f_lower_products hP A (fun i => (he i).1) hi
    (fun i => hprod _ (htx (e i).property)) ?_ rfl ht
  intro S hS hl
  refine le_trans (card_le_card_of_injOn A ?_ hi.injOn) (hsmall S hS hl)
  intro i h
  exact mem_inter.mpr ⟨(e i).property, mem_powersetCard.mpr ⟨(mem_filter.mp h).2,(he i).2⟩⟩

end KiwiLean.P16a.Critical
