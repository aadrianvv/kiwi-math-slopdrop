module

public import KiwiLean.Wave50_8Periods
public import KiwiLean.Wave50_8UniformLimit
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring

/-! Finite inclusion–exclusion from contained cuts to exact cuts in Wave 50.8.
The signed reindexing takes the contained-cut identity as a premise. The
canonical theorem discharges it with the periodic-word count. -/
@[expose] public section
namespace KiwiLean.Wave50_8ExactReindex

open Finset
open scoped ArithmeticFunction.Moebius

/-- Retain the cuts divisible by d, then divide their positions by d. -/
def scaledCuts (d : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (J.filter (d ∣ ·)).image (· / d)

private theorem scaledCuts_card_le (d : ℕ) (J : Finset ℕ) :
    (scaledCuts d J).card ≤ J.card :=
  card_image_le.trans (card_filter_le _ _)

private theorem scaledCuts_insert_bad {d a : ℕ} (ha : ¬ d ∣ a) (J : Finset ℕ) :
    scaledCuts d (insert a J) = scaledCuts d J := by
  simp [scaledCuts, filter_insert, ha]

private theorem scaledCuts_eq_image {d : ℕ} {J : Finset ℕ} (hJ : ∀ x ∈ J, d ∣ x) :
    scaledCuts d J = J.image (· / d) := by
  rw [scaledCuts, filter_eq_self.mpr hJ]

private theorem divide_injOn {d : ℕ} {J : Finset ℕ} (hJ : ∀ x ∈ J, d ∣ x) :
    Set.InjOn (fun x : ℕ => x/d) (J : Set ℕ) := by
  intro a ha b hb h
  calc
    a = d * (a/d) := (Nat.mul_div_cancel' (hJ a ha)).symm
    _ = d * (b/d) := congrArg (d * ·) h
    _ = b := Nat.mul_div_cancel' (hJ b hb)

private theorem image_subsets_injOn {d : ℕ} {J : Finset ℕ} (hJ : ∀ x ∈ J, d ∣ x) :
    Set.InjOn (fun s : Finset ℕ => s.image (· / d)) (J.powerset : Set (Finset ℕ)) := by
  have hinj := divide_injOn hJ
  intro A hA B hB h
  change A.image (· / d) = B.image (· / d) at h
  have hAJ : A ⊆ J := mem_powerset.mp hA
  have hBJ : B ⊆ J := mem_powerset.mp hB
  apply Subset.antisymm
  · intro a ha
    have hm : a/d ∈ B.image (· / d) := by rw [← h]; exact mem_image_of_mem _ ha
    obtain ⟨b,hb,he⟩ := mem_image.mp hm
    exact hinj (hBJ hb) (hAJ ha) he ▸ hb
  · intro b hb
    have hm : b/d ∈ A.image (· / d) := by rw [h]; exact mem_image_of_mem _ hb
    obtain ⟨a,ha,he⟩ := mem_image.mp hm
    exact hinj (hAJ ha) (hBJ hb) he ▸ ha

/-- The alternating sign of the cuts discarded when scaling. -/
def discardedSign (d : ℕ) (J : Finset ℕ) : ℤ :=
  (-1) ^ (J.card - (scaledCuts d J).card)

private theorem discardedSign_insert_bad {d a : ℕ} {J : Finset ℕ}
    (ha : ¬ d ∣ a) (hJ : a ∉ J) :
    discardedSign d (insert a J) = -discardedSign d J := by
  rw [discardedSign, discardedSign, scaledCuts_insert_bad ha, card_insert_of_notMem hJ]
  have hc := scaledCuts_card_le d J
  rw [show J.card + 1 - (scaledCuts d J).card = J.card - (scaledCuts d J).card + 1 by omega,
    pow_succ, mul_neg_one]

/-- If some cut is not divisible by d, it pairs terms of opposite signs. If every cut
is divisible, division gives a bijection on subsets and there is no sign change. -/
theorem sum_scaledCuts_signed (d : ℕ) (I : Finset ℕ) (f : Finset ℕ → ℤ) :
    ∑ J ∈ I.powerset, discardedSign d J * f (scaledCuts d J) =
      if ∀ x ∈ I, d ∣ x then ∑ K ∈ (scaledCuts d I).powerset, f K else 0 := by
  classical
  by_cases hI : ∀ x ∈ I, d ∣ x
  · rw [ite_eq_left hI, scaledCuts_eq_image hI, powerset_image, sum_image (image_subsets_injOn hI)]
    apply sum_congr rfl
    intro J hJ
    have hsub : ∀ x ∈ J, d ∣ x := fun x hx => hI x (mem_powerset.mp hJ hx)
    rw [discardedSign, scaledCuts_eq_image hsub, card_image_of_injOn (divide_injOn hsub),
      Nat.sub_self, pow_zero, one_mul]
  · rw [ite_eq_right hI]
    obtain ⟨a, haI, ha⟩ : ∃ a ∈ I, ¬d ∣ a := by simpa only [not_forall, exists_prop] using hI
    rw [← insert_erase haI, sum_powerset_insert (notMem_erase _ _)]
    have hneg : ∑ J ∈ (I.erase a).powerset, discardedSign d (insert a J) * f (scaledCuts d (insert a J)) =
        -(∑ J ∈ (I.erase a).powerset, discardedSign d J * f (scaledCuts d J)) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro J hJ
      have hnot : a ∉ J := fun hm => notMem_erase _ _ (mem_powerset.mp hJ hm)
      rw [discardedSign_insert_bad ha hnot, scaledCuts_insert_bad ha, neg_mul]
    rw [hneg, add_neg_cancel]

private theorem subset_sums_injective_on {f g : Finset ℕ → ℤ} {I : Finset ℕ}
    (h : ∀ J ⊆ I, (∑ K ∈ J.powerset, f K) = ∑ K ∈ J.powerset, g K) :
    f I = g I := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    have he := h I Subset.rfl
    have hI : I ∈ I.powerset := mem_powerset.mpr Subset.rfl
    rw [← sum_erase_add _ f hI, ← sum_erase_add _ g hI] at he
    have hh : ∑ J ∈ I.powerset.erase I, f J = ∑ J ∈ I.powerset.erase I, g J := by
      apply sum_congr rfl
      intro J hJ
      have hsub := mem_powerset.mp (mem_of_mem_erase hJ)
      exact ih J (lt_of_le_of_ne hsub (ne_of_mem_erase hJ)) fun K hK => h K (hK.trans hsub)
    rw [hh] at he
    exact add_left_cancel he

/-- Given the contained-cut divisor formula in terms of a subset sum of exact counts,
the exact-cut divisor formula follows by finite inversion. -/
theorem exact_cut_divisor_of_contained_sums
    (β βcyc : ℕ → Finset ℕ → ℤ) (n : ℕ) (I : Finset ℕ)
    (hContained : ∀ J ⊆ I,
      (n:ℤ) * (∑ K ∈ J.powerset, βcyc n K) =
        ∑ d ∈ n.divisors.filter (fun d => ∀ x ∈ J, d ∣ x),
          μ d * (∑ K ∈ (scaledCuts d J).powerset, β (n/d) K)) :
    (n:ℤ) * βcyc n I = ∑ d ∈ n.divisors, μ d * discardedSign d I * β (n/d) (scaledCuts d I) := by
  classical
  apply subset_sums_injective_on (f := fun K => (n:ℤ)*βcyc n K)
    (g := fun K => ∑ d ∈ n.divisors, μ d * discardedSign d K * β (n/d) (scaledCuts d K))
  intro J hJ
  rw [← mul_sum, hContained J hJ, sum_comm, sum_filter]
  apply sum_congr rfl
  intro d _
  have he : ∑ K ∈ J.powerset, μ d * discardedSign d K * β (n/d) (scaledCuts d K) =
      μ d * ∑ K ∈ J.powerset, discardedSign d K * β (n/d) (scaledCuts d K) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro K _
    rw [mul_assoc]
  rw [he, sum_scaledCuts_signed]
  split_ifs <;> simp

#print axioms sum_scaledCuts_signed
#print axioms exact_cut_divisor_of_contained_sums


open Equiv Equiv.Perm KiwiLean.Wave50_8Necklace

/-- The one-based positions of all strict adjacent descents. -/
noncomputable def descentSet {n : ℕ} (p : Perm (Fin n)) : Finset ℕ := by
  classical
  exact (range n).filter fun x => ∃ i j : Fin n, j.val = x ∧ j.val = i.val+1 ∧ p j < p i

theorem descentsWithin_iff {n : ℕ} (p : Perm (Fin n)) (J : Finset ℕ) :
    DescentsWithin p J ↔ descentSet p ⊆ J := by
  constructor
  · intro h x hx
    obtain ⟨_, i, j, rfl, hstep, hlt⟩ := mem_filter.mp hx
    exact h hstep hlt
  · intro h i j hstep hlt
    apply h
    exact mem_filter.mpr ⟨mem_range.mpr j.isLt, i, j, rfl, hstep, hlt⟩

/-- Ordinary and one-cycle permutation counts, as integers for the signed formula. -/
noncomputable def containedCount (n : ℕ) (J : Finset ℕ) : ℤ :=
  Nat.card {p : Perm (Fin n) // DescentsWithin p J}

noncomputable def containedCycleCount (n : ℕ) (J : Finset ℕ) : ℤ :=
  Nat.card {p : Perm (Fin n) // p.IsCycleOn Set.univ ∧ DescentsWithin p J}

noncomputable def exactCount (n : ℕ) (J : Finset ℕ) : ℤ :=
  Nat.card {p : Perm (Fin n) // descentSet p = J}

noncomputable def exactCycleCount (n : ℕ) (J : Finset ℕ) : ℤ :=
  Nat.card {p : Perm (Fin n) // p.IsCycleOn Set.univ ∧ descentSet p = J}

private theorem card_subsets_sum {α : Type*} [Finite α] (P : α → Prop)
    (f : α → Finset ℕ) (J : Finset ℕ) :
    (Nat.card {a : α // P a ∧ f a ⊆ J} : ℤ) =
      ∑ K ∈ J.powerset, (Nat.card {a : α // P a ∧ f a = K} : ℤ) := by
  classical
  let e : {a : α // P a ∧ f a ⊆ J} ≃
      Σ K : J.powerset, {a : α // P a ∧ f a = K.val} :=
    { toFun := fun a => ⟨⟨f a.val, mem_powerset.mpr a.property.2⟩, ⟨a.val, a.property.1, rfl⟩⟩
      invFun := fun p => ⟨p.2.val, p.2.property.1, p.2.property.2.symm ▸ mem_powerset.mp p.1.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨K, hK⟩, ⟨a, ha, he⟩⟩
        change f a = K at he
        subst K
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma, Nat.cast_sum, univ_eq_attach]
  exact sum_attach _ (fun K => (Nat.card {a : α // P a ∧ f a = K} : ℤ))

theorem containedCount_eq_sum_exactCount (n : ℕ) (J : Finset ℕ) :
    containedCount n J = ∑ K ∈ J.powerset, exactCount n K := by
  have he : {p : Perm (Fin n) // DescentsWithin p J} ≃
      {p : Perm (Fin n) // True ∧ descentSet p ⊆ J} :=
    Equiv.subtypeEquivRight fun p => (descentsWithin_iff p J).trans ⟨fun h => ⟨trivial, h⟩, And.right⟩
  rw [containedCount, Nat.card_congr he, card_subsets_sum]
  simp only [true_and, exactCount]

theorem containedCycleCount_eq_sum_exactCycleCount (n : ℕ) (J : Finset ℕ) :
    containedCycleCount n J = ∑ K ∈ J.powerset, exactCycleCount n K := by
  have he : {p : Perm (Fin n) // p.IsCycleOn Set.univ ∧ DescentsWithin p J} ≃
      {p : Perm (Fin n) // p.IsCycleOn Set.univ ∧ descentSet p ⊆ J} :=
    Equiv.subtypeEquivRight fun p => and_congr_right' (descentsWithin_iff p J)
  rw [containedCycleCount, Nat.card_congr he, card_subsets_sum]
  rfl

/-- The literal exact-descent identity follows from the literal contained-cut identity.
Only the contained-cut identity for subsets of the queried cut set is required. -/
theorem exact_cut_divisor_identity (n : ℕ) (I : Finset ℕ)
    (hContained : ∀ J ⊆ I, (n:ℤ) * containedCycleCount n J =
      ∑ d ∈ n.divisors.filter (fun d => ∀ x ∈ J, d ∣ x),
        μ d * containedCount (n/d) (J.image (· / d))) :
    (n:ℤ) * exactCycleCount n I =
      ∑ d ∈ n.divisors, μ d * discardedSign d I * exactCount (n/d) (scaledCuts d I) := by
  classical
  apply exact_cut_divisor_of_contained_sums
  intro J hJI
  rw [← containedCycleCount_eq_sum_exactCycleCount, hContained J hJI]
  apply sum_congr rfl
  intro d hd
  have he := scaledCuts_eq_image (mem_filter.mp hd).2
  rw [he, containedCount_eq_sum_exactCount]

/-- Isolate the d=1 term to obtain the signed error in the ranked result. -/
theorem exact_cut_error_identity {n : ℕ} (hn : 0 < n) (I : Finset ℕ)
    (hContained : ∀ J ⊆ I, (n:ℤ) * containedCycleCount n J =
      ∑ d ∈ n.divisors.filter (fun d => ∀ x ∈ J, d ∣ x),
        μ d * containedCount (n/d) (J.image (· / d))) :
    (n:ℤ) * exactCycleCount n I - exactCount n I =
      ∑ d ∈ n.divisors.erase 1, μ d * discardedSign d I * exactCount (n/d) (scaledCuts d I) := by
  rw [exact_cut_divisor_identity n I hContained,
    ← sum_erase_add _ _ (Nat.one_mem_divisors.mpr hn.ne')]
  have hscale : scaledCuts 1 I = I := by simp [scaledCuts]
  simp [discardedSign, hscale]

#print axioms containedCycleCount_eq_sum_exactCycleCount
#print axioms exact_cut_divisor_identity
#print axioms exact_cut_error_identity


/-- On valid one-based cut sets, equality with the literal descent set has
the same meaning as the adjacent-comparison predicate in the direct proof. -/
theorem descentSet_eq_iff_hasCuts {n : ℕ} {I : Finset ℕ} (hI : I ⊆ Ico 1 n)
    (p : Perm (Fin n)) : descentSet p = I ↔ KiwiLean.Wave50_8.HasCuts (· ∈ I) p := by
  classical
  constructor
  · intro he i j hstep
    constructor
    · intro hlt
      rw [← he]
      exact mem_filter.mpr ⟨mem_range.mpr j.isLt, i, j, rfl, hstep.symm, hlt⟩
    · intro hj
      have hmem := he.symm ▸ hj
      obtain ⟨_, a, b, heb, hab, hlt⟩ := mem_filter.mp hmem
      have hbj : b = j := Fin.ext heb
      have hai : a = i := Fin.ext (by omega)
      rwa [hai, hbj] at hlt
  · intro h
    ext x
    constructor
    · intro hx
      obtain ⟨_, i, j, rfl, hstep, hlt⟩ := mem_filter.mp hx
      exact (h i j hstep.symm).mp hlt
    · intro hx
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp (hI hx)
      let i : Fin n := ⟨x-1, by omega⟩
      let j : Fin n := ⟨x, hhi⟩
      have he : i.val+1 = j.val := by dsimp [i,j]; omega
      exact mem_filter.mpr ⟨mem_range.mpr hhi, i, j, rfl, he.symm, (h i j he).mpr hx⟩

theorem exactCount_eq_beta {n : ℕ} {I : Finset ℕ} (hI : I ⊆ Ico 1 n) :
    exactCount n I = (KiwiLean.Wave50_8.beta n I : ℤ) := by
  rw [exactCount, KiwiLean.Wave50_8.beta,
    Nat.card_congr (Equiv.subtypeEquivRight (descentSet_eq_iff_hasCuts hI))]

theorem exactCycleCount_eq_betaCycle {n : ℕ} {I : Finset ℕ} (hI : I ⊆ Ico 1 n) :
    exactCycleCount n I = (KiwiLean.Wave50_8.betaCycle n I : ℤ) := by
  rw [exactCycleCount, KiwiLean.Wave50_8.betaCycle]
  congr 1
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun p => and_congr_right' (descentSet_eq_iff_hasCuts hI p))

/-- From the contained-cut divisor formula to the signed real identity for the
canonical exact permutation counts used by the uniform-limit proof. -/
theorem signedDivisorIdentity_of_contained
    (hContained : ∀ n : ℕ, 0 < n → ∀ J ⊆ Ico 1 n,
      (n:ℤ) * containedCycleCount n J =
        ∑ d ∈ n.divisors.filter (fun d => ∀ x ∈ J, d ∣ x),
          μ d * containedCount (n/d) (J.image (· / d))) :
    KiwiLean.Wave50_8.SignedDivisorIdentity := by
  classical
  apply KiwiLean.Wave50_8.signedDivisorIdentity_of_full_int
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  intro I hI
  have hSub : I ⊆ Ico 1 n := (KiwiLean.Wave50_8DivisorLimit.mem_nontrivialCuts_iff.mp hI).1
  have he := exact_cut_divisor_identity n I fun J hJ => hContained n hn J (hJ.trans hSub)
  rw [exactCycleCount_eq_betaCycle hSub] at he
  rw [he]
  apply sum_congr rfl
  intro d hd
  have hSmall :
      KiwiLean.Wave50_8DivisorLimit.scaledCuts d I ⊆ Ico 1 (n/d) := by
    rw [KiwiLean.Wave50_8DivisorLimit.scaledCuts_eq_filter hSub
      (Nat.pos_of_mem_divisors hd).ne' (Nat.dvd_of_mem_divisors hd)]
    exact filter_subset _ _
  rw [discardedSign, show scaledCuts d I = KiwiLean.Wave50_8DivisorLimit.scaledCuts d I from rfl,
    exactCount_eq_beta hSmall]

#print axioms descentSet_eq_iff_hasCuts
#print axioms signedDivisorIdentity_of_contained

/-- The unconditional signed divisor identity for the canonical permutation counts. -/
theorem signedDivisorIdentity : KiwiLean.Wave50_8.SignedDivisorIdentity := by
  apply signedDivisorIdentity_of_contained
  intro n hn J hJ
  exact contained_Cycle_identity hn J (fun x hx => by
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp (hJ hx)
    exact ⟨by omega, hhi⟩)

#print axioms signedDivisorIdentity

end KiwiLean.Wave50_8ExactReindex
