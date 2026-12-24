module

public import KiwiLean.P16a.CriticalPoolRandom
public import KiwiLean.P16a.SharpSumBounds

/-! A sharper restricted-pool union bound. Charging two powers of the
tested support size against the two binomial coefficients saves L². -/

@[expose] public section
namespace KiwiLean.P16a.Critical
open Finset
open scoped Nat.Prime

private noncomputable def hitRate (N m s : ℕ) : ℝ :=
  (s:ℝ)^2 / (100*((N:ℝ)+1)*m)

private lemma hit_term (N s : ℕ) {m : ℕ} (hm : 0 < m) :
    (N.choose s:ℝ)*m.choose (s+1)*hitRate N m s ^ (s+1) ≤ (1/2:ℝ)^(s+1) := by
  by_cases hs : s ≤ N
  swap
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hs),Nat.cast_zero,zero_mul,zero_mul]
    positivity
  have hw := SharpSum.choose_weight s s (Nat.succ_pos N)
  rw [Nat.cast_succ] at hw
  have hx : (s:ℝ)/((N:ℝ)+1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast (show s ≤ N+1 by omega))
  have h₁ : (N.choose s:ℝ)*((s:ℝ)/(N+1))^(s+1) ≤ 3^s :=
    (mul_le_mul (Nat.cast_le.mpr (Nat.choose_le_choose s (Nat.le_succ N)))
      (pow_le_pow_of_le_one (by positivity) hx (Nat.le_succ s)) (by positivity)
      (by positivity)).trans hw
  have h₂ := SharpSum.choose_weight (s+1) s hm
  have he : hitRate N m s = ((s:ℝ)/(N+1) * (s/m)) * (1/100) := by
    unfold hitRate
    field_simp
  rw [he,mul_pow,← mul_assoc,mul_pow,mul_mul_mul_comm]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    (by positivity : 0 ≤ (1/100:ℝ)^(s+1))).trans ?_
  rw [← mul_pow,pow_succ,← mul_assoc,← mul_pow,pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
    (by norm_num) (by positivity)

variable {P : Finset ℕ} {X : Finset (Finset ℕ)} {n m t r L : ℕ}

private lemma hit_estimate (hm : 0 < m) (hr : 3 ≤ r)
    (hs : 100*((P.card:ℝ)+1)*m*(L:ℝ)^(r-2) ≤ (X.card:ℝ)*r.factorial)
    {s : ℕ} (hsl : s ≤ L) :
    (s.choose r:ℝ) ≤ X.card * hitRate P.card m s := by
  refine (Nat.choose_le_pow_div _ _).trans ?_
  unfold hitRate
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hsl) (r-2))
    (by positivity : 0 ≤ 100*((P.card:ℝ)+1)*m)).trans hs
  rw [show (s:ℝ)^r = (s:ℝ)^(r-2) * s^2 by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (s:ℝ))]

/-- At each support size s the failing samples form at most a fraction
2^(-s-1) of all samples. The estimate includes s larger than the pool. -/
theorem sample_restricted_sharp (hm : 0 < m) (hX : m ≤ X.card) (hr : 3 ≤ r)
    (hs : 100*((P.card:ℝ)+1)*m*(L:ℝ)^(r-2) ≤ (X.card:ℝ)*r.factorial) :
    ∃ T ∈ X.powersetCard m, ∀ S ⊆ P, S.card ≤ L → (T ∩ S.powersetCard r).card ≤ S.card := by
  let Ω := X.powersetCard m
  let E (s : ℕ) (S : Finset ℕ) := Ω.filter fun T => s+1 ≤ (T ∩ (X ∩ S.powersetCard r)).card
  let U (s : ℕ) := (P.powersetCard s).biUnion (E s)
  have hw : Ω.card = X.card.choose m := card_powersetCard _ _
  have hw₀ : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr (by rw [hw]; exact Nat.choose_pos hX)
  have hbound (s : ℕ) (hsl : s ≤ L) : ((U s).card : ℝ) ≤ (Ω.card:ℝ)*(1/2:ℝ)^(s+1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hit_term P.card s hm) hw₀.le)
    rw [← mul_assoc,← mul_assoc,mul_comm (Ω.card:ℝ),mul_assoc,mul_assoc,
      ← card_powersetCard,← nsmul_eq_mul,← sum_const]
    apply le_trans (b := ∑ S ∈ P.powersetCard s, ((E s S).card:ℝ))
    · exact_mod_cast (card_biUnion_le (s := P.powersetCard s) (t := E s))
    apply sum_le_sum
    intro S hS
    obtain ⟨_,hsc⟩ := mem_powersetCard.mp hS
    rw [hw,← mul_assoc]
    apply Random.sample_bound inter_subset_left (hm.trans_le hX)
    refine le_trans (Nat.cast_le.mpr (card_le_card inter_subset_right)) ?_
    rw [card_powersetCard,hsc]
    exact hit_estimate hm hr hs hsl
  have he (k : ℕ) : (∑ s ∈ range k, (1/2:ℝ)^(s+1)) + (1/2:ℝ)^k = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,pow_succ]
      linarith
  have hbad : ((range (L+1)).biUnion U).card < Ω.card := by
    apply (Nat.cast_lt (α := ℝ)).mp
    apply lt_of_le_of_lt (b := ∑ s ∈ range (L+1), ((U s).card:ℝ))
    · exact_mod_cast (card_biUnion_le (s := range (L+1)) (t := U))
    refine lt_of_le_of_lt (sum_le_sum (fun s h => hbound s (Nat.lt_succ_iff.mp
      (mem_range.mp h)))) ?_
    rw [← mul_sum]
    have hh : (∑ s ∈ range (L+1), (1/2:ℝ)^(s+1)) < 1 := by
      linarith only [he (L+1), show 0 < (1/2:ℝ)^(L+1) by positivity]
    exact (mul_lt_mul_of_pos_left hh hw₀).trans_eq (mul_one _)
  obtain ⟨T,ht,hgood⟩ := exists_mem_notMem_of_card_lt_card hbad
  refine ⟨T,ht,fun S hS hl => ?_⟩
  have hsub := (mem_powersetCard.mp ht).1
  by_contra! h
  apply hgood
  refine mem_biUnion.mpr ⟨S.card,mem_range.mpr (by omega),
    mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨hS,rfl⟩,mem_filter.mpr ⟨ht,?_⟩⟩⟩
  rwa [← inter_assoc, inter_eq_left.mpr hsub]

theorem restricted_lower_sharp (hP : P ⊆ Nat.primesLE n) (hX : X ⊆ P.powersetCard r)
    (hprod : ∀ A ∈ X, (∏ p ∈ A, p) ≤ n) (hm : P.card + t ≤ X.card) (ht : 0 < t)
    (hr : 3 ≤ r)
    (hs : 100*((P.card:ℝ)+1)*(P.card+t:ℕ)*(L:ℝ)^(r-2) ≤ (X.card:ℝ)*r.factorial) :
    L + 1 ≤ f (π n+t) n := by
  obtain ⟨T,hT,hsmall⟩ := sample_restricted_sharp (by omega : 0 < P.card + t) hm hr hs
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
