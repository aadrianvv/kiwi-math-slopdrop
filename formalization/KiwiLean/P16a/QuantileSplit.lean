module

public import KiwiLean.P16a.QuantileRank
public import KiwiLean.P16a.QuantileDiscard

/-! Split a dense family by the number of large prime factors after
removing the strict upper tail and the integers with many small primes. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Real
open scoped Nat.Prime Classical

noncomputable def largeCount (n x : ℕ) :=
  (x.primeFactors.filter (fun p : ℕ => exp ((log (log n))^6) < (p:ℝ))).card

lemma good_card {n x : ℕ} (h : good n x) :
    (x.primeFactors.card:ℝ) ≤ log (log n)/100 + largeCount n x := by
  have he := card_filter_add_card_filter_not (s := x.primeFactors)
    (fun p : ℕ => (p:ℝ) ≤ exp ((log (log n))^6))
  simp only [not_le] at he
  rw [← he,Nat.cast_add]
  exact add_le_add h.le le_rfl

/-- The layer at r+1 offsets the strict tail above it. At least one of
the three large-prime regimes retains the required excess. -/
lemma quantile_split {n r t d : ℕ} {A : Finset ℕ} {M : ℝ} (hm : 0 < M)
    (hA : A ⊆ Icc 1 n) (ha : A.card = π n + t) (htail : (omegaTail n (r+1)).card < t)
    (hlayer : M ≤ (#{x ∈ Icc 1 n | x.primeFactors.card = r+1}:ℝ))
    (hbad : (#{x ∈ Icc 1 n | ¬good n x} : ℝ) ≤ M/10) :
    ∃ B ⊆ A, (∀ x ∈ B, good n x ∧ x.primeFactors.card ≤ r+1) ∧
      (((π n:ℝ)+M/4 ≤ B.card ∧ ∀ x ∈ B, largeCount n x ≤ 1) ∨
       (M/4 ≤ (B.card:ℝ) ∧ ∀ x ∈ B, 2 ≤ largeCount n x ∧ largeCount n x < d) ∨
       (M/4 ≤ (B.card:ℝ) ∧ ∀ x ∈ B, d ≤ largeCount n x)) := by
  let T := omegaTail n (r+2)
  let L := (Icc 1 n).filter (fun x => x.primeFactors.card = r+1)
  let D := (Icc 1 n).filter (fun x => ¬ good n x)
  let S := (A \ T) \ D
  have hsub : S ⊆ A := sdiff_subset.trans sdiff_subset
  have hg (x) (hx : x ∈ S) : good n x ∧ x.primeFactors.card ≤ r+1 := by
    have hi := hA (hsub hx)
    obtain ⟨hx',hd⟩ := mem_sdiff.mp hx
    exact ⟨by_contra fun h => hd (mem_filter.mpr ⟨hi,h⟩),
      le_of_not_gt fun h => (mem_sdiff.mp hx').2 (mem_filter.mpr ⟨hi,h⟩)⟩
  have hTL : T.card + L.card < t := by
    have hdis : Disjoint T L := by
      refine disjoint_left.mpr fun x hx hx' => ?_
      exact (Nat.ne_of_gt (show r+1 < x.primeFactors.card from (mem_filter.mp hx).2))
        (mem_filter.mp hx').2
    rw [← card_union_of_disjoint hdis]
    refine lt_of_le_of_lt (card_le_card ?_) htail
    exact union_subset (omegaTail_anti (by omega)) fun x hx =>
      mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.ge⟩
  have hs : (π n:ℝ) + 3*M/4 < S.card := by
    refine lt_of_lt_of_le (b := (π n:ℝ) + 9*M/10) (by linarith only [hm]) ?_
    have h₁ : A.card ≤ (A \ T).card + T.card := card_le_card_sdiff_add_card
    have h₂ : (A \ T).card ≤ S.card + D.card := card_le_card_sdiff_add_card
    have h₃ : (π n:ℝ) + L.card ≤ S.card + (D.card:ℝ) := by
      exact_mod_cast (show π n + L.card ≤ S.card + D.card by omega)
    change M ≤ (L.card:ℝ) at hlayer
    change (D.card:ℝ) ≤ M/10 at hbad
    linarith only [h₃, hlayer, hbad]
  let B₁ := S.filter fun x => largeCount n x ≤ 1
  let B₂ := S.filter fun x => 2 ≤ largeCount n x ∧ largeCount n x < d
  let B₃ := S.filter fun x => d ≤ largeCount n x
  have hsum : S.card ≤ B₁.card + B₂.card + B₃.card := by
    have hu : S ⊆ B₁ ∪ B₂ ∪ B₃ := by
      intro x hx
      simp only [B₁,B₂,B₃,mem_union,mem_filter,hx,true_and]
      omega
    exact (card_le_card hu).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  rcases le_or_gt ((π n:ℝ)+M/4) (B₁.card:ℝ) with h₁ | h₁
  · exact ⟨B₁,(filter_subset _ _).trans hsub,fun x hx => hg x (mem_filter.mp hx).1,
      .inl ⟨h₁,fun _ hx => (mem_filter.mp hx).2⟩⟩
  rcases le_or_gt (M/4) (B₂.card:ℝ) with h₂ | h₂
  · exact ⟨B₂,(filter_subset _ _).trans hsub,fun x hx => hg x (mem_filter.mp hx).1,
      .inr (.inl ⟨h₂,fun _ hx => (mem_filter.mp hx).2⟩)⟩
  have h₃ : M/4 ≤ (B₃.card:ℝ) := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr hsum
    push_cast at hh
    linarith only [hh,hs,h₁,h₂]
  exact ⟨B₃,(filter_subset _ _).trans hsub,fun x hx => hg x (mem_filter.mp hx).1,
    .inr (.inr ⟨h₃,fun _ hx => (mem_filter.mp hx).2⟩)⟩

end KiwiLean.P16a
