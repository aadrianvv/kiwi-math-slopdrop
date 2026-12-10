module

public import KiwiLean.Audit2_3Shapes
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The unordered-pair parity charge for sextic monomial covers. -/

@[expose] public section
namespace KiwiLean.Audit2_3

open Finset
open scoped Sym2

variable {α : Type*} [DecidableEq α]

/-- The distinct unordered pairs from a set of variables. -/
def pairsOf (S : Finset α) : Finset (Sym2 α) := S.offDiag.image Sym2.mk.uncurry

theorem mem_pairsOf_mk {S : Finset α} {i j : α} :
    s(i,j) ∈ pairsOf S ↔ i ∈ S ∧ j ∈ S ∧ i ≠ j := by
  rw [pairsOf, mem_image]
  constructor
  · rintro ⟨⟨x,y⟩, hxy, heq⟩
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hxy
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hx,hy,hne⟩
    · exact ⟨hy,hx,hne.symm⟩
  · rintro ⟨hi,hj,hne⟩
    exact ⟨(i,j), mem_offDiag.mpr ⟨hi,hj,hne⟩, rfl⟩

theorem pairsOf_card (S : Finset α) : (pairsOf S).card = S.card.choose 2 :=
  Sym2.card_image_offDiag S

/-- Every variable in the pair occurs at least twice. -/
def repeatsPair (p : Sym2 α) (m : Multiset α) : Prop :=
  ∀ x ∈ p.toFinset, 2 ≤ m.count x

instance (p : Sym2 α) (m : Multiset α) : Decidable (repeatsPair p m) :=
  inferInstanceAs (Decidable (∀ x ∈ p.toFinset, 2 ≤ m.count x))

theorem repeatsPair_mk {i j : α} {m : Multiset α} :
    repeatsPair s(i,j) m ↔ 2 ≤ m.count i ∧ 2 ≤ m.count j := by
  simp [repeatsPair, Sym2.toFinset_mk_eq]

/-- The members of a sextic shadow in a pair block, counted by the erased variables. -/
def pairShadowSize (p : Sym2 α) (m : Sym α 6) : ℕ :=
  (m.val.toFinset.filter fun x => repeatsPair p (m.val.erase x)).card

/-- A sextic contributes at those pairs whose block shadows have odd cardinality. -/
def oddPairCount (m : Sym α 6) : ℕ :=
  ((pairsOf m.val.toFinset).filter fun p => Odd (pairShadowSize p m)).card

private def pairCharge (m : Sym α 6) : ℕ :=
  if shape m = ({4,2} : Multiset ℕ) then 1 else if shape m = {2,2,2} then 3 else 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pairCharge_small : ∀ k : Fin 7, ∀ t : Sym (Fin k.val) (6-k.val),
    oddPairCount (addFullSupport (by omega : k.val ≤ 6) t) = pairCharge (addFullSupport (by omega) t) := by
  decide +kernel

private theorem pairCharge_fullSupport {k : ℕ} (hk : k ≤ 6) (m : Sym (Fin k) 6)
    (hm : m.val.toFinset = univ) : oddPairCount m = pairCharge m := by
  obtain ⟨t,he⟩ := exists_addFullSupport hk m hm
  simpa only [he] using pairCharge_small ⟨k, by omega⟩ t

private theorem pair_map_injOn {β : Type*} [DecidableEq β] {S : Finset α} {f : α → β}
    (hf : Set.InjOn f (S : Set α)) : Set.InjOn (Sym2.map f) (pairsOf S : Set (Sym2 α)) := by
  intro p hp q hq he
  induction p using Sym2.ind with
  | h x y =>
    induction q using Sym2.ind with
    | h u v =>
      obtain ⟨hx,hy,_⟩ := mem_pairsOf_mk.mp hp
      obtain ⟨hu,hv,_⟩ := mem_pairsOf_mk.mp hq
      change s(f x,f y) = s(f u,f v) at he
      rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨hf hx hu h₁, hf hy hv h₂⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨hf hx hv h₁, hf hy hu h₂⟩)

private theorem pairsOf_image {β : Type*} [DecidableEq β] {S : Finset α} {f : α → β}
    (hf : Set.InjOn f (S : Set α)) :
    pairsOf (S.image f) = (pairsOf S).image (Sym2.map f) := by
  ext p
  induction p using Sym2.ind with
  | h u v =>
    constructor
    · intro hp
      obtain ⟨hu,hv,hne⟩ := mem_pairsOf_mk.mp hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨s(x,y),mem_pairsOf_mk.mpr ⟨hx,hy,fun h => hne (congrArg f h)⟩,rfl⟩
    · intro hp
      obtain ⟨p,hp,he⟩ := mem_image.mp hp
      induction p using Sym2.ind with
      | h x y =>
        obtain ⟨hx,hy,hne⟩ := mem_pairsOf_mk.mp hp
        have hp' : s(f x,f y) ∈ pairsOf (S.image f) := mem_pairsOf_mk.mpr
          ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy, fun he => hne (hf hx hy he)⟩
        exact he ▸ hp'

private theorem pairShadowSize_map {β : Type*} [DecidableEq β]
    (m : Sym α 6) {f : α → β} (hf : Set.InjOn f (m.val.toFinset : Set α))
    (p : Sym2 α) (hp : p ∈ pairsOf m.val.toFinset) :
    pairShadowSize (p.map f) (m.map f) = pairShadowSize p m := by
  induction p using Sym2.ind with
  | h i j =>
    obtain ⟨hi,hj,_⟩ := mem_pairsOf_mk.mp hp
    have transfer (x : α) (hx : x ∈ m.val.toFinset) :
        repeatsPair s(f i,f j) ((m.val.map f).erase (f x)) ↔ repeatsPair s(i,j) (m.val.erase x) := by
      have cnt (y : α) (hy : y ∈ m.val.toFinset) :
          ((m.val.map f).erase (f x)).count (f y) = (m.val.erase x).count y := by
        have hcount := count_map_of_injOn hf m Subset.rfl hy
        change (m.val.map f).count (f y) = m.val.count y at hcount
        by_cases he : y = x
        · subst y
          rw [Multiset.count_erase_self, Multiset.count_erase_self, hcount]
        · rw [Multiset.count_erase_of_ne (fun h => he (hf hy hx h)), Multiset.count_erase_of_ne he,
            hcount]
      simp only [repeatsPair_mk, cnt i hi, cnt j hj]
    unfold pairShadowSize
    change ((m.val.map f).toFinset.filter fun x => repeatsPair s(f i,f j) ((m.val.map f).erase x)).card =
      (m.val.toFinset.filter fun x => repeatsPair s(i,j) (m.val.erase x)).card
    rw [Multiset.toFinset_map]
    have himg :
        ((m.val.toFinset.image f).filter fun x => repeatsPair s(f i,f j) ((m.val.map f).erase x)) =
          (m.val.toFinset.filter fun x => repeatsPair s(i,j) (m.val.erase x)).image f := by
      ext x
      rw [mem_filter, mem_image, mem_image]
      constructor
      · rintro ⟨⟨y,hy,rfl⟩, h⟩
        exact ⟨y, mem_filter.mpr ⟨hy,(transfer y hy).mp h⟩,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        obtain ⟨hy,h⟩ := mem_filter.mp hy
        exact ⟨⟨y,hy,rfl⟩,(transfer y hy).mpr h⟩
    rw [himg, card_image_of_injOn]
    exact fun _ hx _ hy he => hf (mem_filter.mp hx).1 (mem_filter.mp hy).1 he

private theorem oddPairCount_map {β : Type*} [DecidableEq β]
    (m : Sym α 6) {f : α → β} (hf : Set.InjOn f (m.val.toFinset : Set α)) :
    oddPairCount (m.map f) = oddPairCount m := by
  unfold oddPairCount
  change ((pairsOf (m.val.map f).toFinset).filter fun p => Odd (pairShadowSize p (m.map f))).card = _
  rw [Multiset.toFinset_map, pairsOf_image hf]
  have he :
      (((pairsOf m.val.toFinset).image (Sym2.map f)).filter fun p => Odd (pairShadowSize p (m.map f))) =
        ((pairsOf m.val.toFinset).filter fun p => Odd (pairShadowSize p m)).image (Sym2.map f) := by
    ext p
    rw [mem_filter, mem_image, mem_image]
    constructor
    · rintro ⟨⟨q,hq,rfl⟩, h⟩
      exact ⟨q,mem_filter.mpr ⟨hq, (pairShadowSize_map m hf q hq) ▸ h⟩,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨hq,h⟩ := mem_filter.mp hq
      exact ⟨⟨q,hq,rfl⟩,(pairShadowSize_map m hf q hq).symm ▸ h⟩
  rw [he, card_image_of_injOn]
  apply (pair_map_injOn hf).mono
  exact filter_subset _ _

private theorem oddPairCount_eq_charge (m : Sym α 6) : oddPairCount m = pairCharge m := by
  obtain ⟨f,hf,hm⟩ := exists_full_support_encoding m
  have hc := pairCharge_fullSupport (support_card_le m) (m.map f) hm
  have hshape : pairCharge (m.map f) = pairCharge m := by
    simp only [pairCharge, shape_map_of_injOn m hf]
  exact (oddPairCount_map m hf).symm.trans (hc.trans hshape)

private def extendPair (i j k : α) : Sym α 5 :=
  k ::ₛ i ::ₛ i ::ₛ j ::ₛ j ::ₛ Sym.nil

private theorem repeatsPair_iff_extend (i j : α) (hij : i ≠ j) (q : Sym α 5) :
    repeatsPair s(i,j) q.val ↔ ∃ k, q = extendPair i j k := by
  constructor
  · intro h
    obtain ⟨hi,hj⟩ := repeatsPair_mk.mp h
    let base : Multiset α := Multiset.replicate 2 i + Multiset.replicate 2 j
    have hbase : base ≤ q.val := by
      apply Multiset.le_iff_count.mpr
      intro a
      rw [show base = Multiset.replicate 2 i + Multiset.replicate 2 j from rfl, Multiset.count_add]
      by_cases hai : a = i
      · subst a
        simpa only [Multiset.count_replicate, ite_true, ite_eq_right hij.symm, add_zero] using hi
      · by_cases haj : a = j
        · subst a
          simpa only [Multiset.count_replicate, ite_true, ite_eq_right hij, zero_add] using hj
        · simp only [Multiset.count_replicate, ite_eq_right (Ne.symm hai), ite_eq_right (Ne.symm haj), Nat.zero_add, Nat.zero_le]
    obtain ⟨k,hk⟩ : ∃ k, q.val - base = {k} := Multiset.card_eq_one.mp (by
      rw [Multiset.card_sub hbase, q.property]
      simp [base])
    refine ⟨k, Sym.coe_injective ?_⟩
    change q.val = (extendPair i j k).val
    have he := Multiset.sub_add_cancel hbase
    rw [hk] at he
    rw [← he]
    rfl
  · rintro ⟨k,rfl⟩
    rw [repeatsPair_mk]
    change 2 ≤ (k ::ₘ i ::ₘ i ::ₘ j ::ₘ j ::ₘ 0).count i ∧
      2 ≤ (k ::ₘ i ::ₘ i ::ₘ j ::ₘ j ::ₘ 0).count j
    simp only [Multiset.count_cons, Multiset.count_zero, ite_true, ite_eq_right hij, ite_eq_right hij.symm]
    omega

variable [Fintype α]

/-- All quintics containing the square of each label in the pair. -/
def pairBlock (p : Sym2 α) : Finset (Sym α 5) := univ.filter fun q => repeatsPair p q.val

theorem pairBlock_card (p : Sym2 α) (hp : p ∈ pairsOf (univ : Finset α)) :
    (pairBlock p).card = Fintype.card α := by
  induction p using Sym2.ind with
  | h i j =>
    have hne := (mem_pairsOf_mk.mp hp).2.2
    have h : pairBlock s(i,j) = univ.image (extendPair i j) := by
      ext q
      simp only [pairBlock, mem_filter, mem_image, mem_univ, true_and, repeatsPair_iff_extend i j hne]
      exact exists_congr fun k => eq_comm
    rw [h, card_image_of_injective, card_univ]
    exact fun _ _ he => Sym.cons_inj_left _ _ _ |>.mp he


omit [Fintype α] in
private theorem heavyLabel_extendPair {i j k a : α}
    (h : 2 ≤ (extendPair i j k).val.count a) : a = i ∨ a = j := by
  by_contra! hn
  change 2 ≤ (k ::ₘ i ::ₘ i ::ₘ j ::ₘ j ::ₘ 0).count a at h
  simp only [Multiset.count_cons, Multiset.count_zero, ite_eq_right hn.1, ite_eq_right hn.2,
    Nat.add_zero] at h
  split at h <;> omega

omit [Fintype α] in
private theorem shape_extendPair {i j : α} (hij : i ≠ j) (k : α) :
    shape (extendPair i j k) = ({3,2} : Multiset ℕ) ∨ shape (extendPair i j k) = {2,2,1} := by
  have hs : (extendPair i j k).val.toFinset = {k,i,j} := by
    ext x
    simp [extendPair, Sym.coe_cons, Sym.coe_nil]
  have hv : (extendPair i j k).val = k ::ₘ i ::ₘ i ::ₘ j ::ₘ j ::ₘ 0 := rfl
  by_cases hki : k = i
  · subst k
    left
    rw [shape,hs,hv]
    simp only [insert_idem, insert_val_of_notMem (notMem_singleton.mpr hij), singleton_val,
      Multiset.map_cons, Multiset.map_singleton, Multiset.count_cons, Multiset.count_zero,
      ite_true, ite_eq_right hij, ite_eq_right hij.symm]
    rfl
  · by_cases hkj : k = j
    · subst k
      left
      rw [shape,hs,hv, show ({j,i,j} : Finset α) = {i,j} by ext x; simp]
      simp only [insert_val_of_notMem (notMem_singleton.mpr hij), singleton_val,
        Multiset.map_cons, Multiset.map_singleton, Multiset.count_cons, Multiset.count_zero,
        ite_true, ite_eq_right hij, ite_eq_right hij.symm]
      exact Multiset.cons_swap _ _ _
    · right
      have hkn : k ∉ ({i,j} : Finset α) := by simp [hki,hkj]
      rw [shape,hs,hv]
      simp only [insert_val_of_notMem hkn, insert_val_of_notMem (notMem_singleton.mpr hij),
        singleton_val, Multiset.map_cons, Multiset.map_singleton, Multiset.count_cons,
        Multiset.count_zero, ite_true, ite_eq_right hij, ite_eq_right hij.symm,
        ite_eq_right hki, ite_eq_right hkj, ite_eq_right (Ne.symm hki), ite_eq_right (Ne.symm hkj)]
      calc
        (1 ::ₘ 2 ::ₘ {2} : Multiset ℕ) = 2 ::ₘ 1 ::ₘ {2} := Multiset.cons_swap _ _ _
        _ = {2,2,1} := congrArg (Multiset.cons 2) (Multiset.cons_swap _ _ _)

private theorem pairBlock_shape {p : Sym2 α} (hp : p ∈ pairsOf (univ : Finset α))
    {q : Sym α 5} (hq : q ∈ pairBlock p) :
    shape q = ({3,2} : Multiset ℕ) ∨ shape q = {2,2,1} := by
  induction p using Sym2.ind with
  | h i j =>
    have hij := (mem_pairsOf_mk.mp hp).2.2
    obtain ⟨k,rfl⟩ := (repeatsPair_iff_extend i j hij q).mp (mem_filter.mp hq).2
    exact shape_extendPair hij k

private theorem pairBlock_unique {p p' : Sym2 α} {q : Sym α 5}
    (hp : p ∈ pairsOf (univ : Finset α)) (hp' : p' ∈ pairsOf (univ : Finset α))
    (hq : q ∈ pairBlock p) (hq' : q ∈ pairBlock p') : p = p' := by
  induction p using Sym2.ind with
  | h i j =>
    have hij := (mem_pairsOf_mk.mp hp).2.2
    obtain ⟨k,rfl⟩ := (repeatsPair_iff_extend i j hij q).mp (mem_filter.mp hq).2
    induction p' using Sym2.ind with
    | h u v =>
      have huv := (mem_pairsOf_mk.mp hp').2.2
      obtain ⟨hu,hv⟩ := repeatsPair_mk.mp (mem_filter.mp hq').2
      rcases heavyLabel_extendPair hu with rfl | rfl <;>
        rcases heavyLabel_extendPair hv with rfl | rfl
      · exact (huv rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (huv rfl).elim

private theorem pairShadowSize_eq (p : Sym2 α) (m : Sym α 6) :
    pairShadowSize p m = ((shadow m) ∩ pairBlock p).card := by
  unfold pairShadowSize
  apply card_bij (fun a ha => m.erase a (Multiset.mem_toFinset.mp (mem_filter.mp ha).1))
  · intro a ha
    apply mem_inter.mpr
    exact ⟨mem_filter.mpr ⟨mem_univ _, Multiset.erase_le _ _⟩,
       mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩⟩
  · intro a ha b hb h
    have hae := Sym.cons_erase (Multiset.mem_toFinset.mp (mem_filter.mp ha).1 : a ∈ m)
    have hbe := Sym.cons_erase (Multiset.mem_toFinset.mp (mem_filter.mp hb).1 : b ∈ m)
    exact (Sym.cons_inj_left _ _ _).mp ((congrArg (Sym.cons a) h).symm.trans (hae.trans hbe.symm))
  · intro q hq
    obtain ⟨hq₁,hq₂⟩ := mem_inter.mp hq
    obtain ⟨a,rfl⟩ := divides_iff_exists_cons.mp (mem_filter.mp hq₁).2
    have haem : a ∈ Sym.cons a q := Sym.mem_cons_self _ _
    exact ⟨a,mem_filter.mpr ⟨Multiset.mem_toFinset.mpr haem, by
      change repeatsPair p ((a ::ₘ q.val).erase a)
      rw [Multiset.erase_cons_head]
      exact (mem_filter.mp hq₂).2⟩,
      Sym.erase_cons_head _ _ _⟩

private theorem pairBlock_incidence (C : Finset (Sym α 6)) (p : Sym2 α) :
    (∑ q ∈ pairBlock p, multiplicity C q) = ∑ m ∈ C, pairShadowSize p m := by
  let w (q : Sym α 5) := if q ∈ pairBlock p then 1 else 0
  have h := weighted_incidence C w
  calc
    _ = ∑ q, w q * multiplicity C q := by
      simp only [w, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
    _ = _ := by
      rw [h]
      apply sum_congr rfl
      intro m _
      rw [pairShadowSize_eq, ← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one]
      rfl


private theorem pairBlock_charge (C : Finset (Sym α 6)) (hC : IsCover C)
    (hn : Odd (Fintype.card α)) (p : Sym2 α) (hp : p ∈ pairsOf (univ : Finset α)) :
    1 ≤ (C.filter fun m => Odd (pairShadowSize p m)).card + ∑ q ∈ pairBlock p, surplus C q := by
  by_contra! h
  have hz₁ : (C.filter fun m => Odd (pairShadowSize p m)).card = 0 := by omega
  have hz₂ : ∑ q ∈ pairBlock p, surplus C q = 0 := by omega
  have hsum : (∑ m ∈ C, pairShadowSize p m) = Fintype.card α := by
    rw [← pairBlock_incidence]
    calc
      _ = ∑ q ∈ pairBlock p, (1 + surplus C q) := by
        apply sum_congr rfl
        intro q _
        have hh := hC q
        unfold surplus
        omega
      _ = _ := by simp [sum_add_distrib, pairBlock_card p hp, hz₂]
  have hzfun (m : Sym α 6) (hm : m ∈ C) : pairShadowSize p m % 2 = 0 := by
    by_contra! he
    have ho : Odd (pairShadowSize p m) := Nat.odd_iff.mpr (by omega)
    have hmem : m ∈ C.filter (fun m => Odd (pairShadowSize p m)) := mem_filter.mpr ⟨hm, ho⟩
    rw [card_eq_zero.mp hz₁] at hmem
    exact notMem_empty _ hmem
  have hh : (∑ m ∈ C, pairShadowSize p m) % 2 = 1 := Nat.odd_iff.mp (hsum.symm ▸ hn)
  rw [sum_nat_mod, sum_eq_zero hzfun] at hh
  omega

private theorem odd_pair_support {p : Sym2 α} {m : Sym α 6}
    (hp : p ∈ pairsOf (univ : Finset α)) (ho : Odd (pairShadowSize p m)) :
    p ∈ pairsOf m.val.toFinset := by
  induction p using Sym2.ind with
  | h i j =>
    have hij := (mem_pairsOf_mk.mp hp).2.2
    have hpos : 0 < pairShadowSize s(i,j) m := by
      by_contra! h
      have he : pairShadowSize s(i,j) m = 0 := by omega
      simp [he] at ho
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    obtain ⟨hi,hj⟩ := repeatsPair_mk.mp (mem_filter.mp hx).2
    have hi' := hi.trans (Multiset.count_le_of_le i (Multiset.erase_le x m.val))
    have hj' := hj.trans (Multiset.count_le_of_le j (Multiset.erase_le x m.val))
    exact mem_pairsOf_mk.mpr
      ⟨Multiset.mem_toFinset.mpr (Multiset.one_le_count_iff_mem.mp (by omega)),
       Multiset.mem_toFinset.mpr (Multiset.one_le_count_iff_mem.mp (by omega)),hij⟩

private theorem sum_pairOdd (C : Finset (Sym α 6)) :
    (∑ p ∈ pairsOf (univ : Finset α), (C.filter fun m => Odd (pairShadowSize p m)).card) =
      ∑ m ∈ C, oddPairCount m := by
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [← sum_filter, ← card_eq_sum_ones, oddPairCount]
  congr 1
  ext p
  simp only [mem_filter]
  exact ⟨fun ⟨hp,ho⟩ => ⟨odd_pair_support hp ho,ho⟩, fun ⟨hp,ho⟩ => ⟨by
    induction p using Sym2.ind with
    | h i j =>
      exact mem_pairsOf_mk.mpr ⟨mem_univ _,mem_univ _,(mem_pairsOf_mk.mp hp).2.2⟩,ho⟩⟩

private theorem sum_pairSurplus_le (C : Finset (Sym α 6)) :
    (∑ p ∈ pairsOf (univ : Finset α), ∑ q ∈ pairBlock p, surplus C q) ≤
      typeSurplus C {3,2} + typeSurplus C {2,2,1} := by
  simp only [pairBlock, typeSurplus, sum_filter]
  rw [sum_comm, ← sum_add_distrib]
  apply sum_le_sum
  intro q _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  let P := (pairsOf (univ : Finset α)).filter fun p => repeatsPair p q.val
  change P.card * surplus C q ≤ _
  by_cases h : P.Nonempty
  · obtain ⟨p,hp⟩ := h
    have hp₁ := (mem_filter.mp hp).1
    have hp₂ : q ∈ pairBlock p := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
    have hc : P.card ≤ 1 := by
      rw [← card_singleton p]
      apply card_le_card
      intro p' hp'
      exact mem_singleton.mpr (pairBlock_unique (mem_filter.mp hp').1 hp₁
        (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp').2⟩) hp₂)
    apply (Nat.mul_le_mul_right (surplus C q) hc).trans
    rcases pairBlock_shape hp₁ hp₂ with hs | hs <;> simp [hs]
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty, zero_mul]
    exact Nat.zero_le _

/-- On an odd number of variables, every unordered pair charges either a
type-42 sextic, one of three pairs in a type-222 sextic, or a quintic surplus. -/
theorem pair_parity_charge (C : Finset (Sym α 6)) (hC : IsCover C)
    (hn : Odd (Fintype.card α)) :
    (Fintype.card α).choose 2 ≤ typeCount C {4,2} + 3*typeCount C {2,2,2} +
      typeSurplus C {3,2} + typeSurplus C {2,2,1} := by
  have hodd : (∑ m ∈ C, oddPairCount m) ≤ typeCount C {4,2} + 3*typeCount C {2,2,2} := by
    simp only [typeCount, card_eq_sum_ones, sum_filter, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro m _
    rw [oddPairCount_eq_charge]
    unfold pairCharge
    split <;> simp_all
  calc
    (Fintype.card α).choose 2 = ∑ _ ∈ pairsOf (univ : Finset α), 1 := by simp [pairsOf_card]
    _ ≤ ∑ p ∈ pairsOf (univ : Finset α),
        ((C.filter fun m => Odd (pairShadowSize p m)).card + ∑ q ∈ pairBlock p, surplus C q) :=
      sum_le_sum fun p hp => pairBlock_charge C hC hn p hp
    _ = (∑ m ∈ C, oddPairCount m) + ∑ p ∈ pairsOf (univ : Finset α), ∑ q ∈ pairBlock p, surplus C q := by
      rw [sum_add_distrib, sum_pairOdd]
    _ ≤ (typeCount C {4,2} + 3*typeCount C {2,2,2}) + (typeSurplus C {3,2} + typeSurplus C {2,2,1}) :=
      Nat.add_le_add hodd (sum_pairSurplus_le C)
    _ = _ := by ac_rfl

#print axioms pair_parity_charge

end KiwiLean.Audit2_3
