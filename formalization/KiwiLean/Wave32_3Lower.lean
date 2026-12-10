module

public import KiwiLean.Wave32_3CountingDefs
public import KiwiLean.Wave32_3Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Weighted incidence double-counting for the 8/13 lower bound on
triple resolving families. -/
public section

namespace KiwiLean.Wave32_3
open Finset
noncomputable section

private theorem card_filter_sum {α : Type*} (X : Finset α) (p : α → Prop)
    [DecidablePred p] : (X.filter p).card = ∑ x ∈ X, if p x then 1 else 0 := by
  rw [card_eq_sum_ones,sum_filter]

private theorem transpose_count {α β : Type*} (X : Finset α) (Y : Finset β)
    (r : α → β → Prop) [DecidableRel r] :
    (∑ y ∈ Y, (X.filter (fun x => r x y)).card) =
      ∑ x ∈ X, (Y.filter (r x)).card := by
  simp_rw [card_filter_sum]
  exact sum_comm

variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "Supp" => incidenceSupport
local notation "W" => columnsOfWeight
local notation "A" => privateRows
local notation "U" => neighborRows

omit [Fintype α] in
private theorem support_mem {L : Finset (Finset α)} {x : α} {l : Finset α} :
    l ∈ Supp L x ↔ l ∈ L ∧ x ∈ l := mem_filter

omit [Fintype α] in
private theorem support_subset (L : Finset (Finset α)) (x : α) : Supp L x ⊆ L :=
  filter_subset _ _

private theorem private_mem {L : Finset (Finset α)} {l : Finset α} :
    l ∈ A L ↔ l ∈ L ∧ ∃ x : α, Supp L x={l} := by
  simp [privateRows]

private theorem neighbor_mem {L : Finset (Finset α)} {l : Finset α} :
    l ∈ U L ↔ l ∈ L ∧ l ∉ A L ∧ ∃ a ∈ A L, linkedRows L a l := by
  simp [neighborRows]

private theorem private_subset (L : Finset (Finset α)) : A L ⊆ L :=
  fun _ h => (private_mem.mp h).1

private theorem neighbor_subset (L : Finset (Finset α)) : U L ⊆ L :=
  fun _ h => (neighbor_mem.mp h).1

private theorem private_disjoint_neighbor (L : Finset (Finset α)) : Disjoint (A L) (U L) :=
  Finset.disjoint_left.mpr fun _ hl hu => (neighbor_mem.mp hu).2.1 hl

private theorem weight_mem {L : Finset (Finset α)} {j : ℕ} {x : α} :
    x ∈ W L j ↔ (Supp L x).card=j := by
  simp [columnsOfWeight]

private def heavy (L : Finset (Finset α)) : Finset α :=
  univ.filter fun x => 3 ≤ (Supp L x).card

private def excess (L : Finset (Finset α)) : ℕ :=
  ∑ x ∈ heavy L, ((Supp L x).card-2)

private def heavyDegree (L : Finset (Finset α)) (Y : Finset (Finset α)) : ℕ :=
  ∑ l ∈ Y, (l ∩ heavy L).card

omit [Fintype α] in
private theorem incidence_transpose (L : Finset (Finset α))
    (X : Finset α) (Y : Finset (Finset α)) (hy : Y ⊆ L) :
    (∑ l ∈ Y, (l ∩ X).card) = ∑ x ∈ X, (Supp L x ∩ Y).card := by
  have hh (x : α) : (Y.filter fun l => x∈l) = Supp L x ∩ Y := by
    ext l
    simp only [mem_filter,mem_inter,support_mem]
    exact ⟨fun h => ⟨⟨hy h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  have ht := transpose_count X Y (fun x l => x ∈ l)
  simp_rw [hh,filter_mem_eq_inter] at ht
  simpa only [inter_comm X] using ht

private theorem singleton_at_row (L : Finset (Finset α)) (h : CountingObstructions L)
    {l : Finset α} (hl : l∈L) :
    (l ∩ W L 1).card = if l∈A L then 1 else 0 := by
  have hs : ∀ x, x ∈ l ∩ W L 1 ↔ Supp L x={l} := by
    intro x
    simp only [mem_inter,weight_mem]
    constructor
    · intro hx
      obtain ⟨u,hu⟩ := card_eq_one.mp hx.2
      have hh := support_mem.mpr ⟨hl,hx.1⟩
      rw [hu,mem_singleton] at hh
      simpa only [hh] using hu
    · intro hx
      refine ⟨?_,by rw [hx,card_singleton]⟩
      have hm : l ∈ Supp L x := hx ▸ mem_singleton.mpr rfl
      exact (support_mem.mp hm).2
  by_cases ha : l∈A L
  · obtain ⟨x,hx⟩ := (private_mem.mp ha).2
    have hh : l ∩ W L 1 = {x} := by
      ext y
      rw [hs,mem_singleton]
      exact ⟨fun hy => h.support_injective (hy.trans hx.symm),fun hy => hy.symm ▸ hx⟩
    rw [hh,card_singleton,ite_eq_left ha]
  · have hh : l ∩ W L 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact ha (private_mem.mpr ⟨hl,x,(hs x).mp hx⟩)
    rw [hh,card_empty,ite_eq_right ha]

private theorem private_count (L : Finset (Finset α)) (h : CountingObstructions L) :
    (W L 1).card = (A L).card := by
  have ht := incidence_transpose L (W L 1) L (Subset.rfl)
  have he (x : α) (hx : x∈W L 1) : (Supp L x ∩ L).card=1 := by
    rw [inter_eq_left.mpr (support_subset L x)]
    exact weight_mem.mp hx
  rw [sum_const_nat he,Nat.mul_one] at ht
  have hrow :
      (∑ l ∈ L, (l ∩ W L 1).card) = ∑ l ∈ L, if l∈A L then 1 else 0 :=
    sum_congr rfl fun l hl => singleton_at_row L h hl
  rw [hrow,← card_filter_sum,filter_mem_eq_inter,inter_eq_right.mpr (private_subset L)] at ht
  exact ht.symm

private theorem zero_count_le (L : Finset (Finset α)) (h : CountingObstructions L) :
    (W L 0).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  exact h.support_injective ((card_eq_zero.mp (weight_mem.mp hx)).trans
    (card_eq_zero.mp (weight_mem.mp hy)).symm)

private theorem row_partition (L : Finset (Finset α)) (hL : TripleFamily L)
    {l : Finset α} (hl : l∈L) :
    3 = (l ∩ W L 1).card + (l ∩ W L 2).card + (l ∩ heavy L).card := by
  have he (x : α) (hx : x∈l) :
      1 = (if x∈W L 1 then 1 else 0)+(if x∈W L 2 then 1 else 0)+
        (if x∈heavy L then 1 else 0) := by
    have hp : 0<(Supp L x).card := card_pos.mpr ⟨l,support_mem.mpr ⟨hl,hx⟩⟩
    simp only [weight_mem,heavy,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have hs := sum_congr (rfl : l=l) he
  rw [← card_eq_sum_ones,hL l hl] at hs
  simpa only [sum_add_distrib,← card_filter_sum,filter_mem_eq_inter] using hs

private theorem global_incidence (L : Finset (Finset α)) (hL : TripleFamily L)
    (h : CountingObstructions L) :
    2*Fintype.card α+excess L = 3*L.card+(A L).card+2*(W L 0).card := by
  have ht := incidence_transpose L (univ : Finset α) L (Subset.rfl)
  simp only [inter_univ] at ht
  have hsup (x : α) : Supp L x ∩ L = Supp L x := inter_eq_left.mpr (support_subset L x)
  simp_rw [hsup] at ht
  rw [sum_const_nat hL,Nat.mul_comm] at ht
  have hterm (x : α) :
      2+(if x∈heavy L then (Supp L x).card-2 else 0) =
        (Supp L x).card+(if x∈W L 1 then 1 else 0)+(if x∈W L 0 then 2 else 0) := by
    simp only [weight_mem,heavy,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have hs := sum_congr (rfl : (univ : Finset α)=univ) (fun x _ => hterm x)
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,Nat.nsmul_eq_mul,card_univ,
    Nat.mul_comm (Fintype.card α) 2,Nat.mul_comm (W L 0).card 2,Nat.mul_one] at hs
  rw [← ht,private_count L h] at hs
  exact hs

private def crossTwo (L : Finset (Finset α)) : Finset α :=
  (W L 2).filter fun x => (Supp L x ∩ A L).card=1

private def outsideTwo (L : Finset (Finset α)) : Finset α :=
  (W L 2).filter fun x => (Supp L x ∩ A L).card=0

omit [Fintype α] in
private theorem pair_inter_card (Y : Finset α) {a b : α} (hne : a≠b) :
    (({a,b} : Finset α) ∩ Y).card = (if a∈Y then 1 else 0)+(if b∈Y then 1 else 0) := by
  by_cases ha : a∈Y <;> by_cases hb : b∈Y
  · rw [insert_inter_of_mem ha,singleton_inter_of_mem hb]
    simp [ha,hb,hne]
  · rw [insert_inter_of_mem ha,singleton_inter_of_notMem hb]
    simp [ha,hb]
  · rw [insert_inter_of_notMem ha,singleton_inter_of_mem hb]
    simp [ha,hb]
  · rw [insert_inter_of_notMem ha,singleton_inter_of_notMem hb]
    simp [ha,hb]

private theorem cross_pair (L : Finset (Finset α)) {x : α} (hx : x∈crossTwo L) :
    ∃ a b, a∈A L ∧ b∉A L ∧ Supp L x={a,b} := by
  obtain ⟨hw,hc⟩ := mem_filter.mp hx
  obtain ⟨a,b,hab,hs⟩ := card_eq_two.mp (weight_mem.mp hw)
  rw [hs,pair_inter_card (A L) hab] at hc
  by_cases ha : a∈A L <;> by_cases hb : b∈A L
  · simp [ha,hb] at hc
  · exact ⟨a,b,ha,hb,hs⟩
  · exact ⟨b,a,hb,ha,hs.trans (pair_comm _ _)⟩
  · simp [ha,hb] at hc

private theorem cross_pair_mem (L : Finset (Finset α)) {x : α} {a b : Finset α}
    (ha : a∈A L) (hb : b∉A L) (hs : Supp L x={a,b}) : x∈crossTwo L := by
  have hn : a≠b := fun h => hb (h ▸ ha)
  apply mem_filter.mpr
  rw [weight_mem,hs,pair_inter_card (A L) hn]
  simp [ha,hb,hn]

private theorem cross_at_neighbor (L : Finset (Finset α)) (h : CountingObstructions L)
    {l : Finset α} (hl : l∈U L) : (l ∩ crossTwo L).card=1 := by
  obtain ⟨hlL,hlA,a,ha,x,hx⟩ := neighbor_mem.mp hl
  have hm : l ∈ Supp L x := by rw [hx]; simp
  have hex : x ∈ l ∩ crossTwo L :=
    mem_inter.mpr ⟨(support_mem.mp hm).2,cross_pair_mem L ha hlA hx⟩
  apply card_eq_one.mpr
  refine ⟨x,?_⟩
  ext y
  rw [mem_singleton]
  refine ⟨fun hy => ?_,fun hy => hy.symm ▸ hex⟩
  obtain ⟨hyl,hyc⟩ := mem_inter.mp hy
  obtain ⟨b,c,hb,hc,hy⟩ := cross_pair L hyc
  have hls : l ∈ ({b,c}:Finset (Finset α)) := hy ▸ support_mem.mpr ⟨hlL,hyl⟩
  have hcl : c=l := by
    rcases (show l=b ∨ l=c from by simpa using hls) with hh | hh
    · exact (hlA (hh.symm ▸ hb)).elim
    · exact hh.symm
  subst c
  have hba := h.private_neighbor_unique l hlL hlA b hb a ha ⟨y,hy⟩ ⟨x,hx⟩
  exact h.support_injective (hy.trans (hba ▸ hx).symm)

private theorem cross_uses_one_neighbor (L : Finset (Finset α)) {x : α} (hx : x∈crossTwo L) :
    (Supp L x ∩ U L).card=1 := by
  obtain ⟨a,b,ha,hb,hs⟩ := cross_pair L hx
  have hba : a≠b := fun h => hb (h ▸ ha)
  have hbL : b∈L := support_subset L x (by rw [hs]; simp)
  have hbu : b∈U L := neighbor_mem.mpr ⟨hbL,hb,a,ha,x,hs⟩
  have hau : a∉U L := fun hu => (neighbor_mem.mp hu).2.1 ha
  rw [hs,pair_inter_card (U L) hba]
  simp [hau,hbu]

private theorem cross_count (L : Finset (Finset α)) (h : CountingObstructions L) :
    (crossTwo L).card=(U L).card := by
  have hi := incidence_transpose L (crossTwo L) (U L) (neighbor_subset L)
  rw [sum_const_nat (fun _ hx => cross_at_neighbor L h hx),
    sum_const_nat (fun _ hx => cross_uses_one_neighbor L hx)] at hi
  simp only [Nat.mul_one] at hi
  exact hi.symm

private theorem private_two_sum (L : Finset (Finset α)) :
    (∑ l ∈ A L, (l ∩ W L 2).card) =
      2*(internalTwo L).card+(crossTwo L).card := by
  rw [incidence_transpose L (W L 2) (A L) (private_subset L)]
  have he (x : α) (hx : x∈W L 2) :
      (Supp L x ∩ A L).card =
      (if Supp L x ⊆ A L then 2 else 0)+(if (Supp L x ∩ A L).card=1 then 1 else 0) := by
    have hc : (Supp L x).card=2 := weight_mem.mp hx
    by_cases h : Supp L x ⊆ A L
    · rw [inter_eq_left.mpr h,hc]
      simp [h]
    · have hlt : (Supp L x ∩ A L).card < (Supp L x).card := by
        apply card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,?_⟩
        intro he
        exact h (he ▸ inter_subset_right)
      simp only [h,ite_false,zero_add]
      split_ifs <;> omega
  simp_rw [sum_congr rfl he,sum_add_distrib,← sum_filter]
  change ((∑ _ ∈ internalTwo L, 2)+(∑ _ ∈ crossTwo L, 1)) = _
  rw [sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.mul_one,Nat.mul_comm _ 2]

private theorem neighbor_two_sum (L : Finset (Finset α)) :
    (∑ l ∈ U L, (l ∩ W L 2).card) =
      (crossTwo L).card+∑ x ∈ outsideTwo L, (Supp L x ∩ U L).card := by
  rw [incidence_transpose L (W L 2) (U L) (neighbor_subset L)]
  have he (x : α) (hx : x∈W L 2) :
      (Supp L x ∩ U L).card =
      (if (Supp L x ∩ A L).card=1 then 1 else 0)+
        (if (Supp L x ∩ A L).card=0 then (Supp L x ∩ U L).card else 0) := by
    have hc : (Supp L x).card=2 := weight_mem.mp hx
    by_cases h1 : (Supp L x ∩ A L).card=1
    · rw [cross_uses_one_neighbor L (mem_filter.mpr ⟨hx,h1⟩),h1]
      decide
    · by_cases h0 : (Supp L x ∩ A L).card=0
      · simp [h0]
      · have hy : (Supp L x ∩ A L).card ≤ (Supp L x).card := card_le_card inter_subset_left
        have hcap : Supp L x ∩ A L = Supp L x := eq_of_subset_of_card_le inter_subset_left (by omega)
        have hA : Supp L x⊆A L := hcap ▸ inter_subset_right
        have hd : Disjoint (Supp L x) (U L) := (private_disjoint_neighbor L).mono_left hA
        rw [disjoint_iff_inter_eq_empty.mp hd]
        simp [h1,h0]
  simp_rw [sum_congr rfl he,sum_add_distrib,← sum_filter]
  change ((∑ _ ∈ crossTwo L, 1)+∑ x ∈ outsideTwo L, (Supp L x ∩ U L).card) = _
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one]

private def outerTouch (L : Finset (Finset α)) (x : α) (b : Finset α) : Prop :=
  b∈Supp L x ∧ ∃ u∈U L, b≠u ∧ u∈Supp L x

private instance outerTouchDecidable (L : Finset (Finset α)) (x : α) (b : Finset α) :
    Decidable (outerTouch L x b) := Classical.propDecidable _

private theorem outer_touch_at_row (L : Finset (Finset α)) (h : CountingObstructions L)
    {b : Finset α} (hb : b∈L \ A L) :
    ((outsideTwo L).filter (fun x => outerTouch L x b)).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hwx,hxo⟩ := mem_filter.mp hx
  obtain ⟨hwy,hyo⟩ := mem_filter.mp hy
  obtain ⟨hxb,u,hu,hbu,hxu⟩ := hxo
  obtain ⟨hyb,v,hv,hbv,hyv⟩ := hyo
  have pair_eq (z : α) (hz : z∈outsideTwo L) {c : Finset α}
      (hbc : b≠c) (hbz : b∈Supp L z) (hcz : c∈Supp L z) :
      Supp L z={b,c} := by
    symm
    have hs : ({b,c}:Finset (Finset α)) ⊆ Supp L z := by
      intro r hr
      have hh : r=b ∨ r=c := by simpa using hr
      rcases hh with rfl | rfl
      · exact hbz
      · exact hcz
    apply eq_of_subset_of_card_le hs
    rw [weight_mem.mp (mem_filter.mp hz).1,card_pair hbc]
  have hxpair := pair_eq x hwx hbu hxb hxu
  have hypair := pair_eq y hwy hbv hyb hyv
  have huv := h.outer_neighbor_unique b (mem_sdiff.mp hb).1 (mem_sdiff.mp hb).2
    u hu v hv hbu hbv ⟨x,hxpair⟩ ⟨y,hypair⟩
  subst v
  exact h.support_injective (hxpair.trans hypair.symm)

private theorem outer_touch_at_column (L : Finset (Finset α)) {x : α} (hx : x∈outsideTwo L) :
    ((L \ A L).filter (outerTouch L x)).card = (Supp L x ∩ U L).card := by
  classical
  obtain ⟨hw,hout⟩ := mem_filter.mp hx
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (weight_mem.mp hw)
  have hz : Supp L x ∩ A L = ∅ := card_eq_zero.mp hout
  have hB : Supp L x ⊆ L \ A L := by
    intro c hc
    apply mem_sdiff.mpr
    refine ⟨support_subset L x hc,fun h => ?_⟩
    have hh := mem_inter.mpr ⟨hc,h⟩
    rw [hz] at hh
    simp at hh
  have haB : a∈L \ A L := hB (by rw [he]; simp)
  have hbB : b∈L \ A L := hB (by rw [he]; simp)
  have ta : outerTouch L x a ↔ b∈U L := by
    constructor
    · rintro ⟨_,u,hu,hn,hus⟩
      rw [he] at hus
      rcases (show u=a ∨ u=b from by simpa using hus) with h | h
      · exact (hn h.symm).elim
      · rwa [← h]
    · intro hu
      exact ⟨by rw [he]; simp,b,hu,hab,by rw [he]; simp⟩
  have tb : outerTouch L x b ↔ a∈U L := by
    constructor
    · rintro ⟨_,u,hu,hn,hus⟩
      rw [he] at hus
      rcases (show u=a ∨ u=b from by simpa using hus) with h | h
      · rwa [← h]
      · exact (hn h.symm).elim
    · intro hu
      exact ⟨by rw [he]; simp,a,hu,hab.symm,by rw [he]; simp⟩
  have hef : ((L \ A L).filter (outerTouch L x)) =
      (if b∈U L then {a} else ∅) ∪ (if a∈U L then {b} else ∅) := by
    ext z
    by_cases hz : z=a
    · subst z
      by_cases ha : a∈U L <;> by_cases hb : b∈U L <;> simp [haB,ta,ha,hb,hab]
    · by_cases hz' : z=b
      · subst z
        by_cases ha : a∈U L <;> by_cases hb : b∈U L <;> simp [hbB,tb,ha,hb,hz]
      · simp only [mem_filter,outerTouch,he,mem_insert,mem_singleton,hz,hz',or_self,false_and]
        by_cases ha : a∈U L <;> by_cases hb : b∈U L <;> simp [ha,hb,hz,hz']
  rw [hef,he,pair_inter_card (U L) hab]
  by_cases ha : a∈U L <;> by_cases hb : b∈U L <;> simp [ha,hb,hab]

private theorem remaining_neighbor_bound (L : Finset (Finset α)) (h : CountingObstructions L) :
    (∑ x ∈ outsideTwo L, (Supp L x ∩ U L).card) ≤ (L \ A L).card := by
  classical
  have ht := transpose_count (outsideTwo L) (L \ A L) (outerTouch L)
  calc
    _ = ∑ x ∈ outsideTwo L, ((L \ A L).filter (outerTouch L x)).card :=
      sum_congr rfl fun _ hx => (outer_touch_at_column L hx).symm
    _ = ∑ b ∈ L \ A L, ((outsideTwo L).filter (fun x => outerTouch L x b)).card := ht.symm
    _ ≤ _ := by
      simpa only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] using
        (sum_le_sum (fun b hb => outer_touch_at_row L h hb))

private theorem total_in_rows (L : Finset (Finset α)) (hL : TripleFamily L)
    (h : CountingObstructions L) (Y : Finset (Finset α)) (hy : Y⊆L) :
    3*Y.card = (Y∩A L).card + (∑ b ∈ Y, (b∩W L 2).card)+heavyDegree L Y := by
  have hr := sum_congr (rfl : Y=Y) fun b hb => row_partition L hL (hy hb)
  have hh : (∑ b ∈ Y, (b∩W L 1).card) = ∑ b ∈ Y, if b∈A L then 1 else 0 :=
    sum_congr rfl fun _ hb => singleton_at_row L h (hy hb)
  simp only [sum_add_distrib,hh] at hr
  simpa only [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm Y.card 3,← card_filter_sum,
    filter_mem_eq_inter,heavyDegree] using hr

private theorem two_row_bounds (L : Finset (Finset α)) (hL : TripleFamily L)
    (h : CountingObstructions L) :
    3*(A L).card ≤ L.card+heavyDegree L (A L)+2*(internalTwo L).card ∧
    5*(A L).card ≤ L.card+2*heavyDegree L (A L)+heavyDegree L (U L)+4*(internalTwo L).card := by
  have ha := total_in_rows L hL h (A L) (private_subset L)
  rw [inter_self,private_two_sum,cross_count L h] at ha
  have hu := total_in_rows L hL h (U L) (neighbor_subset L)
  rw [inter_comm,disjoint_iff_inter_eq_empty.mp (private_disjoint_neighbor L),card_empty,
    zero_add,neighbor_two_sum,cross_count L h] at hu
  have hAU := card_le_card (union_subset (private_subset L) (neighbor_subset L))
  rw [card_union_of_disjoint (private_disjoint_neighbor L)] at hAU
  have ho := remaining_neighbor_bound L h
  have hb := card_sdiff_add_card_eq_card (private_subset L)
  omega

private theorem exceptional_count (L : Finset (Finset α)) (h : CountingObstructions L) :
    3*(exceptionalThree L).card ≤ (A L).card := by
  have hs : ((exceptionalThree L).biUnion (Supp L)) ⊆ A L := by
    intro l hl
    obtain ⟨x,hx,hxl⟩ := mem_biUnion.mp hl
    exact (mem_filter.mp hx).2 hxl
  have hc := card_le_card hs
  have hw (x : α) (hx : x∈exceptionalThree L) : (Supp L x).card=3 :=
    weight_mem.mp (mem_filter.mp hx).1
  rw [card_biUnion h.exceptional_disjoint,sum_const_nat hw] at hc
  rwa [Nat.mul_comm]

private theorem column_charge (L : Finset (Finset α)) {x : α} (hx : x∈heavy L) :
    5*(Supp L x ∩ A L).card+2*(Supp L x ∩ U L).card ≤
      12*((Supp L x).card-2) + if x∈exceptionalThree L then 3 else 0 := by
  have hd : Disjoint (Supp L x ∩ A L) (Supp L x ∩ U L) :=
    (private_disjoint_neighbor L).mono inter_subset_right inter_subset_right
  have hu : (Supp L x ∩ A L) ∪ (Supp L x ∩ U L) ⊆ Supp L x :=
    union_subset inter_subset_left inter_subset_left
  have hsum := card_le_card hu
  rw [card_union_of_disjoint hd] at hsum
  have hw : 3≤(Supp L x).card := (mem_filter.mp hx).2
  by_cases h : (Supp L x).card=3
  · by_cases ha : Supp L x ⊆ A L
    · have he : x∈exceptionalThree L := mem_filter.mpr ⟨weight_mem.mpr h,ha⟩
      rw [ite_eq_left he]
      omega
    · have hlt : (Supp L x ∩ A L).card < (Supp L x).card := by
        apply card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,?_⟩
        intro he
        exact ha (he ▸ inter_subset_right)
      have he : x∉exceptionalThree L := fun he => ha (mem_filter.mp he).2
      rw [ite_eq_right he]
      omega
  · have he : x∉exceptionalThree L := fun he => h (weight_mem.mp (mem_filter.mp he).1)
    rw [ite_eq_right he]
    omega

private theorem weighted_heavy_bound (L : Finset (Finset α)) (h : CountingObstructions L) :
    5*heavyDegree L (A L)+2*heavyDegree L (U L) ≤ 12*excess L+(A L).card := by
  have hh : exceptionalThree L ⊆ heavy L := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(weight_mem.mp (mem_filter.mp hx).1).ge⟩
  have he := sum_le_sum (s := heavy L) (fun x hx => column_charge L hx)
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hh,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm (exceptionalThree L).card 3] at he
  change 5*(∑ x ∈ heavy L, (Supp L x ∩ A L).card)+2*(∑ x ∈ heavy L, (Supp L x ∩ U L).card)
    ≤ 12*excess L+3*(exceptionalThree L).card at he
  rw [← incidence_transpose L _ _ (private_subset L),
    ← incidence_transpose L _ _ (neighbor_subset L)] at he
  exact he.trans (Nat.add_le_add_left (exceptional_count L h) _)

/-- The weighted incidence count once the local collision obstructions
are established. This is equivalent to the integer lower bound
given by ceiling of eight times (n-1) divided by thirteen. -/
theorem counting_lower_bound (L : Finset (Finset α)) (hL : TripleFamily L)
    (h : CountingObstructions L) :
    8*(Fintype.card α-1) ≤ 13*L.card := by
  have hi := global_incidence L hL h
  obtain ⟨hA,hU⟩ := two_row_bounds L hL h
  have hh := weighted_heavy_bound L h
  have hz := zero_count_le L h
  have ht := h.internal_le_one
  by_cases he : (internalTwo L).card=0
  · omega
  · have hzero := h.no_zero_of_internal (card_pos.mp (Nat.pos_of_ne_zero he))
    omega

/-- Ceiling form of the weighted lower bound. -/
theorem counting_lower_ceil (L : Finset (Finset α)) (hL : TripleFamily L)
    (h : CountingObstructions L) :
    (8*(Fintype.card α-1)+12)/13 ≤ L.card := by
  have hb := counting_lower_bound L hL h
  omega

#print axioms counting_lower_bound
#print axioms counting_lower_ceil

end
end KiwiLean.Wave32_3
