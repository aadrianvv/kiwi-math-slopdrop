module

public import KiwiLean.P16a.UniformHighCore
public import KiwiLean.P16a.CriticalThin

/-! Iterating the thinning estimate in the critical range. The cost of
discarding integers with too many prime factors and the total size of
earlier selections both fit within the initial excess. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real
open scoped Nat.Prime

namespace CriticalUpper

variable {n t ℓ M : ℕ} {L J U b : ℝ} {E : Finset (Finset ℕ)} {A : Finset ℕ}

/-- The target witness size is at most one quarter of the excess. -/
private lemma room (sc : CriticalThin.Scale L J U b ℓ)
    (ht : exp (L-U) = t) (hL : 4 * (200 * ((ℓ:ℝ)+1))^2 ≤ L) :
    4 * ((200*(ℓ+1))^2 * ⌈100*(U+J+exp b*J)⌉₊) ≤ t := by
  have hb : 16*b ≤ L := by
    have hu : (16:ℝ) ≤ (100*(ℓ:ℝ))^2 := by nlinarith only [sc.len]
    have hℓ := sc.ell
    exact (mul_le_mul_of_nonneg_right hu sc.bl.le).trans
      ((mul_comm _ _).le.trans ((le_div_iff₀ (by positivity)).mp sc.small))
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  rw [← mul_assoc]
  refine (mul_le_mul hL sc.gain_le (by positivity) sc.pos.le).trans ?_
  rw [← sc.ep, ← exp_add, ← ht, exp_le_exp]
  linarith only [hb, sc.u_small, sc.j, sc.large]

private lemma label_count (hA : A ⊆ Icc 1 n) (hE : PairFamily A n E) : E.card ≤ n := by
  have hc : E.biUnion id ⊆ Icc 1 n := biUnion_subset.mpr fun i hi => (hE.sub i hi).trans hA
  have hh := card_le_card hc
  rw [card_biUnion hE.disj, Nat.card_Icc] at hh
  have he : E.card ≤ ∑ i ∈ E, (id i).card := by
    simpa using sum_le_sum (s := E) (f := fun _ => 1) (g := fun i => (id i).card)
      (fun i hi => (Nat.le_add_left 1 _).trans (hE.gain i hi))
  omega

private lemma label_size (hE : PairFamily A n E)
    (hA : ∀ x ∈ A, (x.primeFactors.card:ℝ) ≤ 4*(U+J)) (hu : 0 ≤ U+J) :
    ∀ i ∈ E, ((pairSupport n i).card:ℝ) ≤ 8*(U+J) := by
  intro i hi
  have hs : (pairSupport n i).card ≤ ∑ x ∈ i, x.primeFactors.card :=
    (card_le_card inter_subset_left).trans card_biUnion_le
  have hh := Nat.cast_le (α := ℝ) |>.mpr hs
  rw [Nat.cast_sum] at hh
  refine hh.trans ((sum_le_card_nsmul i _ (4*(U+J))
    (fun x hx => hA x (hE.sub i hi hx))).trans ?_)
  rw [nsmul_eq_mul]
  have hi' : (i.card:ℝ) ≤ 2 := by exact_mod_cast hE.size i hi
  linarith only [mul_le_mul_of_nonneg_right hi' hu]

/-- Remove heavy supports before forming labels. Each label contributes a
unit of surplus after removal of its prime above the square root. -/
private lemma forces (hu : 0 ≤ U+J) (hm : 0 < M) (hr : 4 * ((200*(ℓ+1))^2 * M) ≤ t)
    (hbad : (#{x ∈ Icc 1 n | 4*(U+J) < (x.primeFactors.card:ℝ)} : ℝ) ≤ (t:ℝ)/4)
    (hthin : ∀ E : Finset (Finset ℕ), (t:ℝ)/8 ≤ E.card → E.card ≤ n →
      (∀ i ∈ E, ∏ z ∈ pairSupport n i, z ≤ n) →
      (∀ i ∈ E, ((pairSupport n i).card:ℝ) ≤ 8*(U+J)) →
      ∃ T ⊆ E, (T.biUnion (pairSupport n)).card + M ≤ T.card ∧ T.card ≤ 100*(ℓ+1)*M) :
    Forces (π n+t) n ((200*(ℓ+1))^2 * M) := by
  intro A hA ha
  apply witness_iterate_gain (L := 200*(ℓ+1)*M) hm (by rw [mul_pow,sq M,mul_assoc])
  intro B hB hb
  let D := (Icc 1 n).filter fun x => 4*(U+J) < (x.primeFactors.card:ℝ)
  let C := B \ D
  have hc : C ⊆ Icc 1 n := sdiff_subset.trans (hB.trans hA)
  have hc' (x : ℕ) (hx : x ∈ C) : (x.primeFactors.card:ℝ) ≤ 4*(U+J) :=
    le_of_not_gt fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hc hx,h⟩)
  obtain ⟨E,hE⟩ := exists_pairs hc
  have hcnt : (t:ℝ)/8 ≤ E.card := by
    have hsub : C.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt ⊆ Nat.primesLE n :=
      sdiff_subset.trans (biUnion_subset.mpr fun _ hx => primeFactors_subset hc hx)
    have h₁ := (card_le_card hsub).trans_eq (Nat.primesLE_card_eq_primeCounting n)
    have h₂ := hE.count
    have h₃ : B.card ≤ C.card + D.card := card_le_card_sdiff_add_card
    have h₄ : 4 * D.card ≤ t := by
      rw [le_div_iff₀' (by norm_num)] at hbad
      exact_mod_cast hbad
    rw [div_le_iff₀' (by norm_num)]
    exact_mod_cast (show t ≤ 8 * E.card by omega)
  obtain ⟨T,hT,hg,hs⟩ := hthin E hcnt (label_count hc hE) hE.prod (label_size hE hc' hu)
  obtain ⟨X,hX,hx,hsmall⟩ := hE.lift hT
  refine ⟨X,hX.trans sdiff_subset,?_,by omega⟩
  exact hx.trans ((Nat.mul_le_mul_left 2 hs).trans_eq (by ring))

end CriticalUpper

/-- The witness size is at most a constant depending on the graph length
times the gain of one thinning step, uniformly in the initial excess. -/
theorem critical_upper {ℓ : ℕ} (hℓ : 100 ≤ ℓ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → π n + t < n →
      let L := log n
      let J := log L
      let U := log ((n:ℝ)/t)
      ∀ b : ℝ, 1 ≤ b → b ≤ L/(100*(ℓ:ℝ))^2 →
        (1+100/(ℓ:ℝ))*(U+100*J) ≤ 2*√(L*b) →
        f (π n+t) n ≤ (200*(ℓ+1))^2 * ⌈100*(U+J+exp b*J)⌉₊ := by
  have htend := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [htend.eventually_ge_atTop 1024, (tendsto_log_atTop.comp htend).eventually_ge_atTop 2,
    htend.eventually_ge_atTop (4 * (200 * ((ℓ:ℝ)+1))^2),
    eventually_large_support, critical_thin (ι := Finset ℕ) hℓ] with n hl hj hr hbad hthin t ht hk
  intro L J U b hb hsmall hmargin
  have htn : t ≤ n := by omega
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hn : 0 < (n:ℝ) := ht'.trans_le (Nat.cast_le.mpr htn)
  have hu : 0 ≤ U := log_nonneg ((one_le_div ht').mpr (Nat.cast_le.mpr htn))
  have sc : CriticalThin.Scale L J U b ℓ :=
    ⟨hl, rfl, hj, hu, by exact_mod_cast hℓ, hb, hsmall, hmargin⟩
  have ht'' : exp (L-U) = t := by
    unfold L U
    rw [log_div hn.ne' ht'.ne', sub_sub_cancel, exp_log ht']
  have hj' : 0 < J := by linarith only [sc.j]
  apply f_le
  refine CriticalUpper.forces (by positivity : 0 ≤ U+J) (Nat.ceil_pos.mpr (by positivity))
    (CriticalUpper.room sc ht'' hr) (hbad t ht htn) ?_
  intro E hE hc hp hs
  exact hthin t ht htn b hb hsmall hmargin E (pairSupport n) hE hc
    (fun i _ => pairSupport_subset n i) hp hs

end KiwiLean.P16a
