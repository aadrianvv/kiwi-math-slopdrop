module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Decomposing an integer into two large factors and a cofactor. Each
prime power is an indivisible entry, so the two blocks use disjoint
sets of prime divisors even for integers with repeated factors. -/
@[expose] public section

namespace KiwiLean.P16a
open Finset Real

namespace TransitionBlocks

variable {S : Finset ℕ} {w : ℕ → ℝ} {a : ℕ} {u H : ℝ}

/-- Discard entries below the desired average until only a entries
remain or any a entries suffice. -/
private lemma average (ha : a ≤ S.card) (hh : S.card * u ≤ ∑ p ∈ S, w p) :
    ∃ T ⊆ S, T.card = a ∧ a * u ≤ ∑ p ∈ T, w p := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases ha.eq_or_lt with rfl | ha
    · exact ⟨S,Subset.rfl,rfl,hh⟩
    by_cases h : ∀ p ∈ S, u ≤ w p
    · obtain ⟨T,ht,hc⟩ := exists_subset_card_eq ha.le
      refine ⟨T,ht,hc,?_⟩
      have hh := sum_le_sum (s := T) (fun p hp => h p (ht hp))
      rwa [sum_const,nsmul_eq_mul,hc] at hh
    push Not at h
    obtain ⟨p,hp,hlt⟩ := h
    have hc : (S.erase p).card + 1 = S.card := by
      rw [card_erase_of_mem hp]; omega
    have hl : (S.erase p).card * u ≤ ∑ q ∈ S.erase p, w q := by
      rw [← hc,Nat.cast_succ] at hh
      linarith only [hh,hlt,sum_erase_add S w hp]
    obtain ⟨T,ht,he,hu⟩ := ih _ (erase_ssubset hp) (by omega) hl
    exact ⟨T,ht.trans (erase_subset _ _),he,hu⟩

private lemma select (hu : 0 < u) (ht : u ≤ ∑ p ∈ S, w p)
    (ha : S.card * u ≤ a * ∑ p ∈ S, w p) :
    ∃ T ⊆ S, T.card ≤ a ∧ u ≤ ∑ p ∈ T, w p := by
  rcases le_or_gt S.card a with h | h
  · exact ⟨S,Subset.rfl,h,ht⟩
  have ha₀ : 0 < (a:ℝ) := by
    have hc : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (by omega)
    exact pos_of_mul_pos_left ((mul_pos hc hu).trans_le ha) (hu.trans_le ht).le
  have hh : S.card * (u/a) ≤ ∑ p ∈ S, w p := by
    rwa [← mul_div_assoc,div_le_iff₀' ha₀]
  obtain ⟨T,hT,hc,hl⟩ := average h.le hh
  rw [mul_div_cancel₀ _ ha₀.ne'] at hl
  exact ⟨T,hT,hc.le,hl⟩

/-- Minimize the cardinality of a selected block to bound the overshoot
by one entry. -/
private lemma first_block (hu : 0 < u) (ht : u ≤ ∑ p ∈ S, w p)
    (ha : S.card * u ≤ a * ∑ p ∈ S, w p) (hw : ∀ p ∈ S, w p ≤ H) :
    ∃ T ⊆ S, T.card ≤ a ∧ u ≤ ∑ p ∈ T, w p ∧ (∑ p ∈ T, w p) ≤ u+H := by
  obtain ⟨T,hT,hc,hl⟩ := select hu ht ha
  let F := T.powerset.filter fun R => u ≤ ∑ p ∈ R, w p
  have hn : F.Nonempty := ⟨T,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hl⟩⟩
  obtain ⟨R,hR,hmin⟩ := F.exists_min_image Finset.card hn
  obtain ⟨hR,hr⟩ := mem_filter.mp hR
  have hsub := mem_powerset.mp hR
  have hne : R.Nonempty := by
    by_contra! h
    rw [h,sum_empty] at hr
    exact hu.not_ge hr
  obtain ⟨p,hp⟩ := hne
  have hu' : (∑ q ∈ R.erase p, w q) < u := by
    by_contra! h
    have hh := hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset p R).trans hsub),h⟩)
    exact (card_lt_card (erase_ssubset hp)).not_ge hh
  refine ⟨R,hsub.trans hT,(card_le_card hsub).trans hc,hr,?_⟩
  rw [← sum_erase_add R w hp]
  exact add_le_add hu'.le (hw _ (hT (hsub hp)))

private lemma block_support {m : ℕ} (hs : S ⊆ m.primeFactors) :
    (∏ p ∈ S, p ^ m.factorization p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have h := hs (mem_insert_self _ _)
    have h₁ := Nat.prime_of_mem_primeFactors h
    have h₂ : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp h
    have ht : S ⊆ m.primeFactors := (subset_insert _ _).trans hs
    have hprod : 0 < ∏ q ∈ S, q ^ m.factorization q :=
      prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors (ht hq)).pos _
    rw [prod_insert hp,Nat.primeFactors_mul (pow_ne_zero _ h₁.ne_zero) hprod.ne',
      Nat.primeFactors_pow p h₂,h₁.primeFactors,ih ht,singleton_union]

end TransitionBlocks

open TransitionBlocks

/-- Extract two blocks by taking full prime powers. H can be any lower
bound for the logarithmic size of m that is at least 95% of L. -/
theorem transition_blocks {m a b : ℕ} {L H u v : ℝ} (hm : 0 < m)
    (hH : 19*L/20 ≤ H) (hlog : H ≤ log m)
    (hp : ∀ p ∈ m.primeFactors, log (p^(m.factorization p):ℕ) ≤ 3*L/4)
    (hu : 0 < u) (hv : 0 < v) (hs : u+v ≤ L/10)
    (ha : m.primeFactors.card*u ≤ a*H) (hb : m.primeFactors.card*v ≤ b*(L/10)) :
    ∃ A B C : ℕ, m=A*B*C ∧ u ≤ log A ∧ v ≤ log B ∧ A.primeFactors.card ≤ a ∧
      B.primeFactors.card ≤ b := by
  let f (p : ℕ) := p ^ m.factorization p
  let w (p : ℕ) := log (f p)
  let block (T : Finset ℕ) := ∏ p ∈ T, f p
  have he (T : Finset ℕ) (ht : T ⊆ m.primeFactors) :
      log (block T) = ∑ p ∈ T, w p := by
    unfold block
    rw [Nat.cast_prod,log_prod (f := fun p => (f p:ℝ)) (fun p h =>
      (Nat.cast_pos.mpr (pow_pos (Nat.prime_of_mem_primeFactors (ht h)).pos _) :
        0 < (f p:ℝ)).ne')]
  have hm' : m = block m.primeFactors := Nat.prod_primeFactors_pow_factorization hm.ne'
  have hw : H ≤ ∑ p ∈ m.primeFactors, w p :=
    hlog.trans_eq ((congrArg (fun x : ℕ => log x) hm').trans (he _ Subset.rfl))
  obtain ⟨S,hS,hc,hl,hh⟩ := first_block hu (show u ≤ ∑ p ∈ m.primeFactors, w p by
    linarith only [hu,hv,hs,hH,hw]) (ha.trans (mul_le_mul_of_nonneg_left hw
      (Nat.cast_nonneg a))) hp
  let R := m.primeFactors \ S
  have hrem : L/10 ≤ ∑ p ∈ R, w p := by
    have eq : (∑ p ∈ R, w p) + ∑ p ∈ S, w p = ∑ p ∈ m.primeFactors, w p := sum_sdiff hS
    linarith only [hu,hv,hs,hh,hH,hw,eq]
  have hcard : (R.card:ℝ) ≤ m.primeFactors.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
  have hsize := (mul_le_mul_of_nonneg_right hcard hv.le).trans
    (hb.trans (mul_le_mul_of_nonneg_left hrem (Nat.cast_nonneg b)))
  obtain ⟨T,hT,hc',hl'⟩ := select hv (show v ≤ ∑ p ∈ R, w p by linarith only [hu,hs,hrem]) hsize
  have ht : T ⊆ m.primeFactors := hT.trans sdiff_subset
  refine ⟨block S,block T,block (R \ T),?_,hl.trans_eq (he S hS).symm,
    hl'.trans_eq (he T ht).symm,?_,?_⟩
  · have h₁ : block R * block S = block m.primeFactors := prod_sdiff hS
    have h₂ : block (R \ T) * block T = block R := prod_sdiff hT
    exact hm'.trans (by rw [← h₁,← h₂]; ac_rfl)
  · exact (congrArg Finset.card (block_support hS)).trans_le hc
  · exact (congrArg Finset.card (block_support ht)).trans_le hc'

end KiwiLean.P16a
