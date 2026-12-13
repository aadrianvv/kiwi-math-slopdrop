module

public import KiwiLean.P16a.TiltedLabelsTail
public import KiwiLean.P16a.SupportPairs

/-! Disjoint labels of a common size for the tilted upper bound. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter Finset Real
open scoped Nat.Prime

namespace Tilted
variable {n j R : ℕ} {A : Finset ℕ} {S T : Finset (Finset ℕ)}

/-- Trim to R+1 labels. For pairs there can be R+1 additional large primes,
so one spare slot in the budget of small primes suffices. -/
private lemma lift_labels (hS : PairFamily A n S) (hj : 1 ≤ j) (hj' : j ≤ 2)
    (hT : T ⊆ S) (hc : ∀ i ∈ T, i.card = j) (hR : R < T.card)
    (hw : (T.biUnion (pairSupport n)).card+1 ≤ R) : Witness A (j*R) := by
  obtain ⟨Q,hQ,hq⟩ := exists_subset_card_eq (show R+1 ≤ T.card from hR)
  have hsub := hQ.trans hT
  obtain ⟨ha,_,hg⟩ := hS.lift_union hsub
  let X := Q.biUnion id
  have hx : X.card = j*R+j := by
    have hs : (Q : Set (Finset ℕ)).PairwiseDisjoint id :=
      fun _ hi _ hk => hS.disj (hsub hi) (hsub hk)
    unfold X
    rw [card_biUnion hs,sum_congr rfl (f := fun i : Finset ℕ => (id i).card)
      (g := fun _ => j) (fun i hi => hc i (hQ hi)),
      sum_const,smul_eq_mul,hq,Nat.mul_comm,Nat.mul_succ]
  have hsmall : X.biUnion Nat.primeFactors ∩ Nat.primesLE n.sqrt ⊆ T.biUnion (pairSupport n) := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_inter.mp hp
    obtain ⟨x,hm,hpx⟩ := mem_biUnion.mp hp
    obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hm
    exact mem_biUnion.mpr ⟨i,hQ hi,mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,hxi,hpx⟩,hp'⟩⟩
  have hsize : (X.biUnion Nat.primeFactors).card ≤ j*R := by
    have := card_inter_add_card_sdiff (X.biUnion Nat.primeFactors) (Nat.primesLE n.sqrt)
    have := card_le_card hsmall
    change (X.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt).card + Q.card ≤ X.card at hg
    omega
  obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq (show j*R+1 ≤ X.card by omega)
  exact witness_iff.mpr ⟨Y,hY.trans ha,hy,(card_le_card
    (biUnion_subset_biUnion_of_subset_left _ hY)).trans hsize⟩

private lemma uniform_labels (hS : PairFamily A n S) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 ∧ ∃ E ⊆ S, S.card ≤ 2*E.card ∧ ∀ i ∈ E, i.card = j := by
  let B := S.filter fun i => i.card = 1
  let D := S.filter fun i => ¬ i.card = 1
  have h : B.card + D.card = S.card := card_filter_add_card_filter_not _
  rcases le_total D.card B.card with h' | h'
  · exact ⟨1,by decide,by decide,B,filter_subset _ _,by omega,fun _ hi => (mem_filter.mp hi).2⟩
  refine ⟨2,by decide,by decide,D,filter_subset _ _,by omega,?_⟩
  intro i hi
  obtain ⟨his,hne⟩ := mem_filter.mp hi
  have := hS.gain i his
  have := hS.size i his
  omega

end Tilted

/-- After removing large supports, retain many labels of one fixed size.
A witness on their small supports lifts to the original family. -/
theorem tilted_labels :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ≤ n →
      let L := log n
      let J := log L
      let U := log ((n:ℝ)/t)
      ∀ d : ℝ, (J+log J)/2 ≤ d → U-J ≤ 3*√(L*d) →
      ∀ A ⊆ Icc 1 n, A.card = π n+t →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 ∧ ∃ E : Finset (Finset ℕ), (t:ℝ)/16 ≤ E.card ∧
        (∀ i ∈ E, pairSupport n i ⊆ Nat.primesLE n.sqrt) ∧
        (∀ i ∈ E, ∏ p ∈ pairSupport n i, p ≤ n) ∧
        (∀ i ∈ E, (pairSupport n i).card ≤ ⌈10^10*exp (d+10000)/d⌉₊) ∧
        (∀ R : ℕ, ∀ T ⊆ E, R < T.card →
          (T.biUnion (pairSupport n)).card+1 ≤ R → Witness A (j*R)) ∧
        (∀ i ∈ E, i ⊆ A ∧ i.card = j) ∧ (E : Set (Finset ℕ)).PairwiseDisjoint id := by
  filter_upwards [Tilted.labels_tail] with n htail
  intro t ht htn L J U d hd hu A hA ha
  let b := 10^10*exp (d+10000)/d
  let D := (Icc 1 n).filter fun x => b/2 < (x.primeFactors.card:ℝ)
  let C := A \ D
  have hC : C ⊆ Icc 1 n := sdiff_subset.trans hA
  have hgood (x) (hx : x ∈ C) : (x.primeFactors.card:ℝ) ≤ b/2 :=
    le_of_not_gt fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hC hx,h⟩)
  obtain ⟨S,hS⟩ := exists_pairs hC
  obtain ⟨j,hj,hj',E,hE,hcnt,hsize⟩ := Tilted.uniform_labels hS
  refine ⟨j,hj,hj',E,?_,fun i _ => pairSupport_subset n i,
    fun i hi => hS.prod i (hE hi),?_,?_,
    fun i hi => ⟨(hS.sub i (hE hi)).trans sdiff_subset,hsize i hi⟩,
    fun _ hi _ hk => hS.disj (hE hi) (hE hk)⟩
  · have hsub : C.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt ⊆ Nat.primesLE n :=
      sdiff_subset.trans (biUnion_subset.mpr fun _ hx => primeFactors_subset hC hx)
    have := (card_le_card hsub).trans_eq (Nat.primesLE_card_eq_primeCounting n)
    have := hS.count
    have h₁ : A.card ≤ C.card + D.card := card_le_card_sdiff_add_card
    have h₂ : (D.card:ℝ) ≤ (t:ℝ)/10 := htail t ht htn d hd hu
    rw [le_div_iff₀' (by norm_num)] at h₂
    have : 10*D.card ≤ t := by exact_mod_cast h₂
    rw [div_le_iff₀' (by norm_num)]
    exact_mod_cast (show t ≤ 16*E.card by omega)
  · intro i hi
    have hs : (pairSupport n i).card ≤ ∑ x ∈ i, x.primeFactors.card :=
      (card_le_card inter_subset_left).trans card_biUnion_le
    have hh := Nat.cast_le (α := ℝ) |>.mpr hs
    rw [Nat.cast_sum] at hh
    refine Nat.cast_le (α := ℝ) |>.mp (le_trans hh (le_trans ?_ (Nat.le_ceil b)))
    have hh' := sum_le_card_nsmul i (fun x : ℕ => (x.primeFactors.card:ℝ)) (b/2)
      (fun x hx => hgood x (hS.sub i (hE hi) hx))
    rw [nsmul_eq_mul,hsize i hi] at hh'
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl <;> push_cast at hh' <;>
      linarith only [hh',hh,Nat.cast_nonneg (α := ℝ) (pairSupport n i).card]
  · intro R T hT hR hw
    obtain ⟨P,hP,hpr,hs⟩ := Tilted.lift_labels hS hj hj' (hT.trans hE)
      (fun i hi => hsize i (hT hi)) hR hw
    exact ⟨P,hP,hpr,hs.trans_le (card_le_card (supported_mono sdiff_subset Subset.rfl))⟩

end KiwiLean.P16a
