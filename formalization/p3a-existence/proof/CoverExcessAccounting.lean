import KiwiLean.P3aExcess
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace KiwiLean.P3a
open scoped BigOperators Classical

/-- Convolution with the exponent mask, counting copies of the second summand. -/
noncomputable def coverMass (B : Finset ℕ) (g : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ k ∈ B, if k ≤ t then g (t-k) else 0

noncomputable def supportCount (g : ℕ → ℕ) (t : ℕ) : ℕ :=
  if 0 < g t then 1 else 0

theorem coverMass_support_eq_card (B : Finset ℕ) (g : ℕ → ℕ) (t : ℕ) :
    coverMass B (supportCount g) t = Nat.card (NatCoverRep B {j | 0 < g j} t) := by
  let S := B.filter (fun k => k ≤ t ∧ 0 < g (t-k))
  let e : ↥S ≃ NatCoverRep B {j | 0 < g j} t :=
    { toFun := fun k => ⟨k.val, Finset.mem_filter.mp k.property⟩
      invFun := fun k => ⟨k.val, Finset.mem_filter.mpr k.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [←Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  unfold coverMass
  change _ = S.card
  rw [show S.card = ∑ _k ∈ S, (1 : ℕ) by simp]
  unfold S
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k ≤ t <;> simp [hk, supportCount]

private theorem prefix_shift (g : ℕ → ℕ) (k n : ℕ) :
    (∑ t ∈ Finset.range (n+k), if k ≤ t then g (t-k) else 0) =
      ∑ t ∈ Finset.range n, g t := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_zero, Finset.sum_empty]
    apply Finset.sum_eq_zero
    intro t ht
    simp [show ¬ k ≤ t by have := Finset.mem_range.mp ht; omega]
  | succ n ih =>
    rw [show n+1+k = (n+k)+1 by omega, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp

private theorem prefix_stable (g : ℕ → ℕ) {N M : ℕ} (hNM : N ≤ M)
    (hg : ∀ t ≥ N, g t = 0) :
    (∑ t ∈ Finset.range M, g t) = ∑ t ∈ Finset.range N, g t := by
  rw [←Nat.add_sub_of_le hNM, Finset.sum_range_add]
  have hz : (∑ t ∈ Finset.range (M-N), g (N+t)) = 0 := by
    exact Finset.sum_eq_zero fun t _ => hg _ (by omega)
  simp [hz]

/-- Every finitely supported copy casts one contribution for each exponent. -/
theorem prefix_coverMass (B : Finset ℕ) (g : ℕ → ℕ) (N M : ℕ)
    (hg : ∀ t ≥ N, g t = 0) (hM : ∀ k ∈ B, N+k ≤ M) :
    (∑ t ∈ Finset.range M, coverMass B g t) =
       B.card * ∑ t ∈ Finset.range N, g t := by
  unfold coverMass
  rw [Finset.sum_comm]
  calc
    _ = ∑ _k ∈ B, ∑ t ∈ Finset.range N, g t := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkM := hM k hk
      have he := prefix_shift g k (M-k)
      rw [Nat.sub_add_cancel (by omega)] at he
      exact he.trans (prefix_stable g (by omega) hg)
    _ = _ := by simp

theorem coverMass_add (B : Finset ℕ) (f g : ℕ → ℕ) (t : ℕ) :
    coverMass B (fun j => f j + g j) t = coverMass B f t + coverMass B g t := by
  unfold coverMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k ≤ t <;> simp [hk]

theorem prefix_coverExcess_add (B : Finset ℕ) (f g : ℕ → ℕ) (N M : ℕ)
    (hf : ∀ t, 0 < coverMass B f t)
    (hg : ∀ t ≥ N, g t = 0) (hM : ∀ k ∈ B, N+k ≤ M) :
    (∑ t ∈ Finset.range M, (coverMass B (fun j => f j + g j) t - 1)) =
      (∑ t ∈ Finset.range M, (coverMass B f t - 1)) +
        B.card * ∑ t ∈ Finset.range N, g t := by
  rw [←prefix_coverMass B g N M hg hM, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [coverMass_add]
  have h := hf t
  omega

noncomputable def deletedCopies (g : ℕ → ℕ) (t : ℕ) : ℕ := g t - supportCount g t

theorem support_add_deleted (g : ℕ → ℕ) (t : ℕ) :
    supportCount g t + deletedCopies g t = g t := by
  unfold deletedCopies supportCount
  by_cases ht : 0 < g t
  · simp [ht]; omega
  · simp [ht]

/-- Passing from multiplicities to support changes total excess by exactly
the number of weights times the number of copies removed. -/
theorem weighted_cover_exact_excess (B : Finset ℕ) (hz : 0 ∈ B) (g : ℕ → ℕ) (N M : ℕ)
    (hp : ∀ t, 0 < coverMass B (supportCount g) t)
    (hunique : ∀ t ≥ N, coverMass B g t = 1) (hM : ∀ k ∈ B, N+k ≤ M) :
    (∑ t ∈ Finset.range M, (coverMass B g t - 1)) =
      (∑ t ∈ Finset.range M, (Nat.card (NatCoverRep B {j | 0 < g j} t) - 1)) +
        B.card * ∑ t ∈ Finset.range N, deletedCopies g t := by
  have hd (t : ℕ) (ht : N ≤ t) : deletedCopies g t = 0 := by
    have H := Finset.single_le_sum (f := fun k : ℕ => if k ≤ t then g (t-k) else 0)
      (fun _ _ => Nat.zero_le _) hz
    simp only [Nat.zero_le, ite_true, Nat.sub_zero] at H
    change g t ≤ coverMass B g t at H
    rw [hunique t ht] at H
    unfold deletedCopies supportCount
    split <;> omega
  have H := prefix_coverExcess_add B (supportCount g) (deletedCopies g) N M hp hd hM
  simpa only [support_add_deleted, coverMass_support_eq_card] using H

theorem natCoverRep_finite_of_finset (B : Finset ℕ) (T : Set ℕ) (t : ℕ) :
    Finite (NatCoverRep B T t) :=
  Finite.of_injective (fun i : NatCoverRep B T t => (⟨i.val,i.property.1⟩ : ↥B))
    (fun _ _ h => Subtype.ext (congrArg (fun z : ↥B => z.val) h))

noncomputable def coverIndicator (T : Set ℕ) (t : ℕ) : ℕ :=
  if t ∈ T then 1 else 0

theorem coverMass_indicator_eq_card (B : Finset ℕ) (T : Set ℕ) (t : ℕ) :
    coverMass B (coverIndicator T) t = Nat.card (NatCoverRep B T t) := by
  have H (j : ℕ) : 0 < coverIndicator T j ↔ j ∈ T := by
    by_cases h : j ∈ T <;> simp [coverIndicator,h]
  have hT : {j | 0 < coverIndicator T j} = T := Set.ext H
  have hi : supportCount (coverIndicator T) = coverIndicator T := by
    funext j
    simp [supportCount,H]
    rfl
  calc
    _ = coverMass B (supportCount (coverIndicator T)) t := by rw [hi]
    _ = _ := by rw [coverMass_support_eq_card,hT]

/-- With two distinct exponents, no eventually unique cover can be cofinite. -/
theorem finite_excess_cover_missing (B : Finset ℕ) (hz : 0 ∈ B) {k : ℕ}
    (hk : k ∈ B) (hk0 : k ≠ 0) (T : Set ℕ) (N : ℕ)
    (hu : ∀ t ≥ N, Subsingleton (NatCoverRep B T t)) :
    ∃ s ≥ N, s ∉ T := by
  by_contra! h
  let x : NatCoverRep B T (N+k) := ⟨0,hz,Nat.zero_le _,by simpa using h _ (by omega)⟩
  let y : NatCoverRep B T (N+k) := ⟨k,hk,by omega,by simpa using h N le_rfl⟩
  have hs := (hu (N+k) (by omega)).allEq x y
  exact hk0 (congrArg Subtype.val hs).symm

/-- Adding one fresh position increases excess by precisely the number
of exponents, without changing the tail condition. -/
theorem isCoverExcess_add_card (B : Finset ℕ) (hz : 0 ∈ B) {k : ℕ}
    (hk : k ∈ B) (hk0 : k ≠ 0) {E : ℕ} (hE : IsCoverExcess B E) :
    IsCoverExcess B (E + B.card) := by
  obtain ⟨T,N,hp,hu,hE⟩ := hE
  obtain ⟨s,hsN,hs⟩ := finite_excess_cover_missing B hz hk hk0 T N hu
  let u := s+1
  let M := u + B.sup id
  let T' : Set ℕ := insert s T
  let g (j : ℕ) : ℕ := if j = s then 1 else 0
  have hg (j : ℕ) (hj : u ≤ j) : g j = 0 := by simp [g,show j ≠ s by omega]
  have hM (i : ℕ) (hi : i ∈ B) : u+i ≤ M :=
    Nat.add_le_add_left (Finset.le_sup (f := id) hi) u
  have hNM : N ≤ M := by dsimp [M,u]; omega
  have hadd : coverIndicator T' = fun j => coverIndicator T j + g j := by
    funext j
    by_cases hj : j = s
    · subst j
      simp [T',coverIndicator,g,hs]
    · simp [T',coverIndicator,g,hj]
  have hpos (t : ℕ) : 0 < coverMass B (coverIndicator T) t := by
    let := hp t
    let := natCoverRep_finite_of_finset B T t
    rw [coverMass_indicator_eq_card]
    exact Nat.card_pos
  have hone (t : ℕ) (ht : N ≤ t) : Nat.card (NatCoverRep B T t) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨hu t ht,hp t⟩
  have hsum : (∑ j ∈ Finset.range M, (Nat.card (NatCoverRep B T j) - 1)) = E := by
    rw [prefix_stable _ hNM (fun j hj => by rw [hone j hj])]
    exact hE.symm
  have hδ : (∑ j ∈ Finset.range u, g j) = 1 := by
    simp [g,Finset.sum_ite_eq',u,Finset.mem_range]
  refine ⟨T',M,?_,?_,?_⟩
  · intro j
    obtain ⟨x⟩ := hp j
    exact ⟨⟨x.val,x.property.1,x.property.2.1,Set.mem_insert_of_mem _ x.property.2.2⟩⟩
  · intro t ht
    apply (Nat.card_eq_one_iff_unique.mp ?_).1
    rw [←coverMass_indicator_eq_card, hadd, coverMass_add, coverMass_indicator_eq_card, hone t (hNM.trans ht)]
    have H : coverMass B g t = 0 := by
      unfold coverMass
      apply Finset.sum_eq_zero
      intro i hi
      have hh := hM i hi
      by_cases hit : i ≤ t
      · rw [ite_eq_left hit, hg (t-i) (by omega)]
      · simp [hit]
    simp [H]
  · have H := prefix_coverExcess_add B (coverIndicator T) g u M hpos hg hM
    rw [←hadd] at H
    simpa only [coverMass_indicator_eq_card,hsum,hδ,mul_one] using H.symm

theorem isCoverExcess_add_multiple (B : Finset ℕ) (hz : 0 ∈ B) {k : ℕ}
    (hk : k ∈ B) (hk0 : k ≠ 0) {E : ℕ} (hE : IsCoverExcess B E) (m : ℕ) :
    IsCoverExcess B (E + B.card * m) := by
  induction m with
  | zero => simpa using hE
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact isCoverExcess_add_card B hz hk hk0 ih

theorem coverMass_support_pos (B : Finset ℕ) (g : ℕ → ℕ) (t : ℕ)
    (h : 0 < coverMass B g t) : 0 < coverMass B (supportCount g) t := by
  by_contra! h'
  have hg (k : ℕ) (hk : k ∈ B) :
      (if k ≤ t then g (t-k) else 0) = 0 := by
    by_cases hkt : k ≤ t
    · have hle := Finset.single_le_sum
        (f := fun i : ℕ => if i ≤ t then supportCount g (t-i) else 0)
        (fun _ _ => Nat.zero_le _) hk
      change (if k ≤ t then supportCount g (t-k) else 0) ≤ coverMass B (supportCount g) t at hle
      rw [ite_eq_left hkt] at hle ⊢
      by_contra hn
      simp [supportCount,Nat.pos_of_ne_zero hn] at hle
      omega
    · simp [hkt]
  exact h.ne' (Finset.sum_eq_zero hg)

theorem coverMass_support_le (B : Finset ℕ) (g : ℕ → ℕ) (t : ℕ) :
    coverMass B (supportCount g) t ≤ coverMass B g t := by
  unfold coverMass
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k ≤ t
  · rw [ite_eq_left hk, ite_eq_left hk]
    unfold supportCount
    split <;> omega
  · simp [hk]

/-- Every arithmetic stream with a unit tail has its weighted excess in the
same admissible set as Boolean covers. -/
theorem weighted_excess_isCoverExcess (B : Finset ℕ) (hz : 0 ∈ B) {k : ℕ}
    (hk : k ∈ B) (hk0 : k ≠ 0) (g : ℕ → ℕ) (N M : ℕ)
    (hp : ∀ t, 0 < coverMass B g t)
    (hu : ∀ t ≥ N, coverMass B g t = 1) (hM : ∀ i ∈ B, N+i ≤ M) :
    IsCoverExcess B (∑ t ∈ Finset.range M, (coverMass B g t - 1)) := by
  have H (t : ℕ) := coverMass_support_pos B g t (hp t)
  have hc (t : ℕ) : 0 < Nat.card (NatCoverRep B {j | 0 < g j} t) :=
    coverMass_support_eq_card B g t ▸ H t
  have hNM : N ≤ M := by simpa using hM 0 hz
  have h0 : IsCoverExcess B (∑ t ∈ Finset.range M, (Nat.card (NatCoverRep B {j | 0 < g j} t) - 1)) := by
    refine ⟨{j | 0 < g j},M,?_,?_,rfl⟩
    · intro t
      by_contra h
      let := not_nonempty_iff.mp h
      simpa using hc t
    · intro t ht
      apply (Nat.card_eq_one_iff_unique.mp ?_).1
      rw [←coverMass_support_eq_card]
      have h := coverMass_support_le B g t
      rw [hu t (hNM.trans ht)] at h
      have := H t
      omega
  rw [weighted_cover_exact_excess B hz g N M H hu hM]
  exact isCoverExcess_add_multiple B hz hk hk0 h0 _

#print axioms weighted_cover_exact_excess
#print axioms isCoverExcess_add_card
#print axioms weighted_excess_isCoverExcess
end KiwiLean.P3a
