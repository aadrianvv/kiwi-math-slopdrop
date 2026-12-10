module

public import KiwiLean.Audit2_3Shapes
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The one-variable charge equations for sextic covers. -/

@[expose] public section
namespace KiwiLean.Audit2_3

open Finset

variable {α : Type*} [DecidableEq α]

/-- Indicator that the monomial has the given shape and the marked exponent is `k`. -/
def markedWeight {r : ℕ} (i : α) (k : ℕ) (b : Multiset ℕ) (m : Sym α r) : ℕ :=
  if shape m = b ∧ m.val.count i = k then 1 else 0

private theorem shape_at_mark {r : ℕ} (m : Sym α r) (i : α)
    (hi : i ∈ m.val.toFinset) :
    shape m = m.val.count i ::ₘ (m.val.toFinset.erase i).val.map (m.val.count ·) := by
  let S := m.val.toFinset.erase i
  have hS : i ∉ S := notMem_erase _ _
  have hcons : S.cons i hS = m.val.toFinset := by
    rw [cons_eq_insert, insert_erase hi]
  unfold shape
  conv_lhs => rw [← hcons]
  rw [cons_val, Multiset.map_cons]

private theorem sum_markedWeight [Fintype α] {r : ℕ} (m : Sym α r) {k : ℕ} (hk : 0 < k)
    (b : Multiset ℕ) :
    ∑ i, markedWeight i k b m = if shape m = b then b.count k else 0 := by
  by_cases hb : shape m = b
  · simp only [markedWeight, hb, true_and]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← hb, shape, Multiset.count_map]
    have hf : (univ.filter fun i => m.val.count i = k) =
        m.val.toFinset.filter (fun i => m.val.count i = k) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, Multiset.mem_toFinset, ← Multiset.count_pos]
      exact ⟨fun he => ⟨he ▸ hk, he⟩, And.right⟩
    rw [hf]
    change (m.val.toFinset.val.filter (fun i => m.val.count i = k)).card = _
    congr 1
    exact Multiset.filter_congr (fun _ _ => eq_comm)
  · simp [markedWeight, hb]

private def fromTail (i : α) (k t ℓ : ℕ) (S : Finset α) (hS : S.card = ℓ) :
    Sym α (k+t*ℓ) :=
  ⟨Multiset.replicate k i + ∑ a ∈ S, Multiset.replicate t a, by
    rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_sum]
    simp only [Multiset.card_replicate, sum_const, nsmul_eq_mul, hS, Nat.cast_id]
    rw [Nat.mul_comm ℓ t]⟩

private theorem count_fromTail (i a : α) (k t ℓ : ℕ) (S : Finset α) (hS : S.card = ℓ) :
    (fromTail i k t ℓ S hS).val.count a = (if i = a then k else 0) + (if a ∈ S then t else 0) := by
  simp [fromTail, Multiset.count_add, Multiset.count_sum', Multiset.count_replicate]

private theorem support_fromTail (i : α) {k t ℓ : ℕ} (hk : 0 < k) (ht : 0 < t)
    (S : Finset α) (hS : S.card = ℓ) : (fromTail i k t ℓ S hS).val.toFinset = insert i S := by
  ext a
  rw [Multiset.mem_toFinset, ← Multiset.count_pos, count_fromTail, mem_insert]
  by_cases h : a = i <;> by_cases hm : a ∈ S <;> simp_all [eq_comm]

private theorem shape_fromTail (i : α) {k t ℓ : ℕ} (hk : 0 < k) (ht : 0 < t)
    (S : Finset α) (hS : S.card = ℓ) (hi : i ∉ S) :
    shape (fromTail i k t ℓ S hS) = k ::ₘ Multiset.replicate ℓ t := by
  let m := fromTail i k t ℓ S hS
  have he := support_fromTail i hk ht S hS
  have hr : m.val.toFinset.erase i = S := by rw [he, erase_insert hi]
  have him : i ∈ m.val.toFinset := by rw [he]; exact mem_insert_self _ _
  change shape m = _
  rw [shape_at_mark m i him, hr, count_fromTail, ite_eq_left rfl, ite_eq_right hi, add_zero]
  congr 1
  have hmap : S.val.map (m.val.count ·) = S.val.map (fun _ => t) := by
    apply Multiset.map_congr rfl
    intro a ha
    have ha' : a ∈ S := ha
    have hne : i ≠ a := fun e => hi (e ▸ ha')
    rw [count_fromTail, ite_eq_right hne, ite_eq_left ha', zero_add]
  rw [hmap, Multiset.map_const', show S.val.card = ℓ from hS]

private theorem tail_profile {k t ℓ : ℕ} (hk : 0 < k) (i : α) (m : Sym α (k+t*ℓ))
    (hb : shape m = k ::ₘ Multiset.replicate ℓ t) (hc : m.val.count i = k) :
    let S := m.val.toFinset.erase i
    S.card = ℓ ∧ ∀ a ∈ S, m.val.count a = t := by
  let S := m.val.toFinset.erase i
  have hi : i ∈ m.val.toFinset :=
    Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (hc.symm ▸ hk))
  rw [shape_at_mark m i hi, hc, Multiset.cons_inj_right] at hb
  change S.card = ℓ ∧ ∀ a ∈ S, m.val.count a = t
  constructor
  · have h := congrArg Multiset.card hb
    rw [Multiset.card_map] at h
    change S.val.card = (Multiset.replicate ℓ t).card at h
    exact h.trans (Multiset.card_replicate ℓ t)
  · intro a ha
    have hm : m.val.count a ∈ S.val.map (m.val.count ·) := Multiset.mem_map.mpr ⟨a,ha,rfl⟩
    rw [hb] at hm
    exact Multiset.eq_of_mem_replicate hm

/-- The other variables of a marked monomial of this type form an `ℓ`-subset
of the variables outside the mark. -/
private theorem markedWeight_uniform_tail [Fintype α] (i : α) {k t ℓ : ℕ}
    (hk : 0 < k) (ht : 0 < t) :
    ∑ m : Sym α (k+t*ℓ), markedWeight i k (k ::ₘ Multiset.replicate ℓ t) m =
      (Fintype.card α-1).choose ℓ := by
  simp only [markedWeight]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [← Finset.card_univ (α := α), ← card_erase_of_mem (mem_univ i), ← card_powersetCard]
  refine card_bij' (fun m _ => m.val.toFinset.erase i)
    (fun S hS => fromTail i k t ℓ S (mem_powersetCard.mp hS).2) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hb,hc⟩ := (mem_filter.mp hm).2
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _),
      (tail_profile hk i m hb hc).1⟩
  · intro S hS
    obtain ⟨hss, hSc⟩ := mem_powersetCard.mp hS
    have hi : i ∉ S := fun h => notMem_erase i _ (hss h)
    exact mem_filter.mpr ⟨mem_univ _, shape_fromTail i hk ht S hSc hi,
      by rw [count_fromTail, ite_eq_left rfl, ite_eq_right hi, add_zero]⟩
  · intro m hm
    obtain ⟨hb,hc⟩ := (mem_filter.mp hm).2
    have hp := (tail_profile hk i m hb hc).2
    apply Sym.ext
    apply Multiset.ext.mpr
    intro a
    change (fromTail i k t ℓ (m.val.toFinset.erase i) _).val.count a = m.val.count a
    rw [count_fromTail]
    by_cases ha : a = i
    · subst a
      simpa using hc.symm
    · rw [ite_eq_right (Ne.symm ha), zero_add]
      split_ifs with ha'
      · exact (hp a ha').symm
      · exact (Multiset.count_eq_zero_of_notMem fun hm' => ha'
          (mem_erase.mpr ⟨ha, Multiset.mem_toFinset.mpr hm'⟩)).symm
  · intro S hS
    rw [support_fromTail i hk ht, erase_insert]
    exact fun hi => notMem_erase i _ ((mem_powersetCard.mp hS).1 hi)

private def variableTable (read : ℕ → Multiset ℕ → ℕ) (i : α) (M : Sym α 6) : Prop :=
  read 5 [5] = markedWeight i 6 [6] M + markedWeight i 5 [5,1] M ∧
  read 4 [4,1] =
    markedWeight i 5 [5,1] M + 2 * markedWeight i 4 [4,1,1] M + markedWeight i 4 [4,2] M ∧
  read 3 [3,2] =
    markedWeight i 4 [4,2] M + markedWeight i 3 [3,3] M + markedWeight i 3 [3,2,1] M ∧
  read 3 [3,1,1] =
    markedWeight i 4 [4,1,1] M + markedWeight i 3 [3,2,1] M + 3 * markedWeight i 3 [3,1,1,1] M

private def eraseRead (i : α) (M : Sym α 6) (k : ℕ) (b : Multiset ℕ) : ℕ :=
  ∑ a ∈ M.val.toFinset.attach, markedWeight i k b (eraseVariable M a)

private theorem eraseVariable_injective (M : Sym α 6) : Function.Injective (eraseVariable M) := by
  intro a b h
  apply Subtype.ext
  apply (Sym.cons_inj_left a.val b.val (eraseVariable M b)).mp
  have ha : a.val ::ₛ eraseVariable M a = M :=
    Sym.cons_erase (Multiset.mem_toFinset.mp a.property)
  have hb : b.val ::ₛ eraseVariable M b = M :=
    Sym.cons_erase (Multiset.mem_toFinset.mp b.property)
  rw [← h, ha, h, hb]

private instance (i : α) (M : Sym α 6) : Decidable (variableTable (eraseRead i M) i M) := by
  unfold variableTable
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem variableTable_small : ∀ (k : Fin 7) (t : Sym (Fin k.val) (6-k.val))
    (i : Fin k.val), 3 ≤ (addFullSupport (by omega) t).val.count i →
      variableTable (eraseRead i (addFullSupport (by omega) t)) i
      (addFullSupport (by omega) t) := by
  decide +kernel

private theorem markedWeight_map {β : Type*} [DecidableEq β] {r : ℕ} {f : α → β}
    {S : Finset α} (hf : Set.InjOn f (S : Set α)) (M : Sym α r)
    (hS : M.val.toFinset ⊆ S) {i : α} (hi : i ∈ S) (k : ℕ) (b : Multiset ℕ) :
    markedWeight (f i) k b (M.map f) = markedWeight i k b M := by
  simp only [markedWeight, shape_map_of_injOn M (hf.mono hS), count_map_of_injOn hf M hS hi]

variable [Fintype α]

private theorem eraseRead_eq_shadow (i : α) (M : Sym α 6) (k : ℕ) (b : Multiset ℕ) :
    eraseRead i M k b = ∑ q ∈ shadow M, markedWeight i k b q := by
  rw [eraseRead, shadow_eq_eraseImage, sum_image (eraseVariable_injective M).injOn]

private theorem variableTable_shadow (i : α) (M : Sym α 6) :
    variableTable (fun k b => ∑ q ∈ shadow M, markedWeight i k b q) i M := by
  by_cases hi : 3 ≤ M.val.count i
  · have him : i ∈ M.val.toFinset := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
    obtain ⟨f,hf,hfull⟩ := exists_full_support_encoding M
    have hbound := support_card_le M
    obtain ⟨t,ht⟩ := exists_addFullSupport hbound (M.map f) hfull
    have hbig : 3 ≤ (addFullSupport hbound t).val.count (f i) := by
      rwa [ht, count_map_of_injOn hf M Subset.rfl him]
    have htable : variableTable (eraseRead (f i) (M.map f)) (f i) (M.map f) := by
      rw [← ht]
      exact variableTable_small ⟨M.val.toFinset.card, by omega⟩ t (f i) hbig
    have hread (k : ℕ) (b : Multiset ℕ) :
        eraseRead (f i) (M.map f) k b = ∑ q ∈ shadow M, markedWeight i k b q := by
      rw [eraseRead_eq_shadow]
      apply shadow_sum_map_of_injOn M hf
      intro q hq
      exact markedWeight_map hf q (fun _ hx => Multiset.mem_toFinset.mpr
        (Multiset.mem_of_le (mem_shadow_iff.mp hq) (Multiset.mem_toFinset.mp hx))) him k b
    simpa only [variableTable, hread, markedWeight_map hf M Subset.rfl him] using htable
  · have hread (k : ℕ) (hk : 3 ≤ k) (b : Multiset ℕ) :
        (∑ q ∈ shadow M, markedWeight i k b q) = 0 := by
      apply sum_eq_zero
      intro q hq
      have hle := (Multiset.le_iff_count.mp (mem_shadow_iff.mp hq)) i
      rw [markedWeight]
      exact ite_eq_right fun ⟨_, h⟩ => by omega
    have hz (k : ℕ) (hk : 3 ≤ k) (b : Multiset ℕ) : markedWeight i k b M = 0 := by
      rw [markedWeight]
      exact ite_eq_right fun ⟨_, h⟩ => by omega
    simp only [variableTable, hread 5 (by decide), hread 4 (by decide), hread 3 (by decide),
      hz 6 (by decide), hz 5 (by decide), hz 4 (by decide), hz 3 (by decide), mul_zero, add_zero,
      and_self]

private def markedSurplus (C : Finset (Sym α 6)) (i : α) (k : ℕ) (b : Multiset ℕ) : ℕ :=
  ∑ q, markedWeight i k b q * surplus C q

private def markedCount (C : Finset (Sym α 6)) (i : α) (k : ℕ) (b : Multiset ℕ) : ℕ :=
  ∑ M ∈ C, markedWeight i k b M

private theorem sum_markedSurplus (C : Finset (Sym α 6)) {k : ℕ} (hk : 0 < k)
    (b : Multiset ℕ) : ∑ i, markedSurplus C i k b = b.count k * typeSurplus C b := by
  unfold markedSurplus
  rw [sum_comm]
  simp_rw [← sum_mul, sum_markedWeight _ hk, ite_mul, zero_mul]
  rw [← sum_filter, ← mul_sum, typeSurplus]

private theorem sum_markedCount (C : Finset (Sym α 6)) {k : ℕ} (hk : 0 < k)
    (b : Multiset ℕ) : ∑ i, markedCount C i k b = b.count k * typeCount C b := by
  unfold markedCount
  rw [sum_comm]
  simp_rw [sum_markedWeight _ hk]
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.mul_comm, typeCount]
  simp only [Nat.cast_id]

private theorem marked_incidence (C : Finset (Sym α 6)) (hC : IsCover C)
    (i : α) (k : ℕ) (b : Multiset ℕ) :
    (∑ q : Sym α 5, markedWeight i k b q) + markedSurplus C i k b =
      ∑ M ∈ C, ∑ q ∈ shadow M, markedWeight i k b q := by
  unfold markedSurplus
  rw [← sum_add_distrib, ← weighted_incidence]
  apply sum_congr rfl
  intro q _
  have h : 1 + surplus C q = multiplicity C q := by
    have := hC q
    unfold surplus
    omega
  rw [← h, Nat.mul_add, Nat.mul_one]

private theorem variable_equations (C : Finset (Sym α 6)) (hC : IsCover C)
    (i : α) :
    let n := Fintype.card α
    (1 + markedSurplus C i 5 [5] = markedCount C i 6 [6] + markedCount C i 5 [5,1]) ∧
    (n-1 + markedSurplus C i 4 [4,1] =
      markedCount C i 5 [5,1] + 2 * markedCount C i 4 [4,1,1] + markedCount C i 4 [4,2]) ∧
    (n-1 + markedSurplus C i 3 [3,2] =
      markedCount C i 4 [4,2] + markedCount C i 3 [3,3] + markedCount C i 3 [3,2,1]) ∧
    ((n-1).choose 2 + markedSurplus C i 3 [3,1,1] =
      markedCount C i 4 [4,1,1] + markedCount C i 3 [3,2,1] + 3 * markedCount C i 3 [3,1,1,1]) := by
  let n := Fintype.card α
  have hFive : (∑ q : Sym α 5, markedWeight i 5 [5] q) = 1 :=
    (markedWeight_uniform_tail (k := 5) (t := 1) (ℓ := 0) i (by decide) (by decide)).trans
      (Nat.choose_zero_right _)
  have hFourOne : (∑ q : Sym α 5, markedWeight i 4 [4,1] q) = n-1 :=
    (markedWeight_uniform_tail (k := 4) (t := 1) (ℓ := 1) i (by decide) (by decide)).trans
      (Nat.choose_one_right _)
  have hThreeTwo : (∑ q : Sym α 5, markedWeight i 3 [3,2] q) = n-1 :=
    (markedWeight_uniform_tail (k := 3) (t := 2) (ℓ := 1) i (by decide) (by decide)).trans
      (Nat.choose_one_right _)
  have hThreeOneOne : (∑ q : Sym α 5, markedWeight i 3 [3,1,1] q) = (n-1).choose 2 :=
    markedWeight_uniform_tail (k := 3) (t := 1) (ℓ := 2) i (by decide) (by decide)
  have h1 := marked_incidence C hC i 5 [5]
  have h2 := marked_incidence C hC i 4 [4,1]
  have h3 := marked_incidence C hC i 3 [3,2]
  have h4 := marked_incidence C hC i 3 [3,1,1]
  simp_rw [hFive, fun M => (variableTable_shadow i M).1, sum_add_distrib] at h1
  simp_rw [hFourOne, fun M => (variableTable_shadow i M).2.1, sum_add_distrib, ← mul_sum] at h2
  simp_rw [hThreeTwo, fun M => (variableTable_shadow i M).2.2.1, sum_add_distrib] at h3
  simp_rw [hThreeOneOne, fun M => (variableTable_shadow i M).2.2.2, sum_add_distrib, ← mul_sum] at h4
  exact ⟨h1,h2,h3,h4⟩

private theorem parity_defect {n x6 x51 x411 x42 s5 s41 : ℕ}
    (hn : ¬2 ∣ n) (h1 : 1+s5 = x6+x51)
    (h2 : n-1+s41 = x51+2*x411+x42) : 1 ≤ x42+x6+s41+s5 := by omega

/-- The variable-parity defect bound, equation (2). -/
theorem variable_parity (C : Finset (Sym α 6)) (hC : IsCover C)
    (hn : ¬2 ∣ Fintype.card α) :
    Fintype.card α ≤ typeCount C [4,2] + typeCount C [6] + typeSurplus C [4,1] + typeSurplus C [5] := by
  have hlocal (i : α) : 1 ≤ markedCount C i 4 [4,2] + markedCount C i 6 [6] +
      markedSurplus C i 4 [4,1] + markedSurplus C i 5 [5] := by
    obtain ⟨h1,h2,_,_⟩ := variable_equations C hC i
    exact parity_defect hn h1 h2
  have hsum := sum_le_sum (s := (univ : Finset α)) (fun i _ => hlocal i)
  simp only [sum_const, nsmul_eq_mul, card_univ, mul_one, sum_add_distrib] at hsum
  simp only [sum_markedCount C (b := ([4,2] : Multiset ℕ)) (by decide : 0 < 4),
    sum_markedCount C (b := ([6] : Multiset ℕ)) (by decide : 0 < 6),
    sum_markedSurplus C (b := ([4,1] : Multiset ℕ)) (by decide : 0 < 4),
    sum_markedSurplus C (b := ([5] : Multiset ℕ)) (by decide : 0 < 5)] at hsum
  simpa only [Nat.cast_id, show ([4,2] : Multiset ℕ).count 4 = 1 by decide,
    show ([6] : Multiset ℕ).count 6 = 1 by decide,
    show ([4,1] : Multiset ℕ).count 4 = 1 by decide,
    show ([5] : Multiset ℕ).count 5 = 1 by decide, one_mul] using hsum

private theorem twice_choose_two (p : ℕ) : 2 * p.choose 2 = p*(p-1) := by
  have hm : (p*(p-1))%2 = 0 := by
    rw [Nat.mul_mod]
    by_cases hp : p%2 = 0
    · simp [hp]
    · have h' : (p-1)%2 = 0 := by omega
      simp [h']
  rw [Nat.choose_two_right]
  have h := Nat.div_add_mod (p*(p-1)) 2
  rwa [hm, add_zero] at h

private theorem mod_three_defect {n x6 x51 x411 x42 x33 x321 x3111 s5 s41 s32 s311 : ℕ}
    (hn : ¬3 ∣ n) (h1 : 1+s5 = x6+x51)
    (h2 : n-1+s41 = x51+2*x411+x42) (h3 : n-1+s32 = x42+x33+x321)
    (h4 : (n-1).choose 2+s311 = x411+x321+3*x3111) : 1 ≤ x6+x33+s311+s41+s5+s32 := by
  let p := n - 1
  have hmod : (2*p.choose 2)%3 = 0 := by
    rw [twice_choose_two, Nat.mul_mod]
    by_cases hp : p%3 = 0
    · simp [hp]
    · have h' : (p-1)%3 = 0 := by dsimp [p] at *; omega
      simp [h']
  dsimp [p] at hmod
  omega

/-- The variable-modulo-three defect bound, equation (4). -/
theorem variable_mod_three (C : Finset (Sym α 6)) (hC : IsCover C)
    (hn : ¬3 ∣ Fintype.card α) :
    Fintype.card α ≤ typeCount C [6] + 2 * typeCount C [3,3] + typeSurplus C [3,1,1] +
      typeSurplus C [4,1] + typeSurplus C [5] + typeSurplus C [3,2] := by
  have hlocal (i : α) : 1 ≤ markedCount C i 6 [6] + markedCount C i 3 [3,3] +
      markedSurplus C i 3 [3,1,1] + markedSurplus C i 4 [4,1] +
      markedSurplus C i 5 [5] + markedSurplus C i 3 [3,2] := by
    obtain ⟨h1,h2,h3,h4⟩ := variable_equations C hC i
    exact mod_three_defect hn h1 h2 h3 h4
  have hsum := sum_le_sum (s := (univ : Finset α)) (fun i _ => hlocal i)
  simp only [sum_const, nsmul_eq_mul, card_univ, mul_one, sum_add_distrib] at hsum
  simp only [sum_markedCount C (b := ([6] : Multiset ℕ)) (by decide : 0 < 6),
    sum_markedCount C (b := ([3,3] : Multiset ℕ)) (by decide : 0 < 3),
    sum_markedSurplus C (b := ([3,1,1] : Multiset ℕ)) (by decide : 0 < 3),
    sum_markedSurplus C (b := ([4,1] : Multiset ℕ)) (by decide : 0 < 4),
    sum_markedSurplus C (b := ([5] : Multiset ℕ)) (by decide : 0 < 5),
    sum_markedSurplus C (b := ([3,2] : Multiset ℕ)) (by decide : 0 < 3)] at hsum
  simpa only [Nat.cast_id, show ([6] : Multiset ℕ).count 6 = 1 by decide,
    show ([3,3] : Multiset ℕ).count 3 = 2 by decide,
    show ([3,1,1] : Multiset ℕ).count 3 = 1 by decide,
    show ([4,1] : Multiset ℕ).count 4 = 1 by decide,
    show ([5] : Multiset ℕ).count 5 = 1 by decide,
    show ([3,2] : Multiset ℕ).count 3 = 1 by decide, one_mul] using hsum

#print axioms variable_parity
#print axioms variable_mod_three

end KiwiLean.Audit2_3
