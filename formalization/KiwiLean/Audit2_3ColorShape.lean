module

public import KiwiLean.Audit2_3Basic
public import KiwiLean.Audit2_3Color
public import KiwiLean.Audit2_3ColorTypes
import Mathlib.SetTheory.Cardinal.Finite

/-! Parameterizations of the positive-slack types in the sum coloring. -/

@[expose] public section
namespace KiwiLean.Audit2_3

open Finset

variable {α : Type*} [DecidableEq α]

private theorem support_nsmul (s : Multiset α) {k : ℕ} (hk : k ≠ 0) :
    (k • s).toFinset = s.toFinset := by
  ext a
  simp [Multiset.mem_nsmul, hk]

private theorem uniform_shape_support {r k l : ℕ} {m : Sym α r}
    (hm : shape m = Multiset.replicate l k) :
    m.val.toFinset.card = l ∧ m.val = k • m.val.toFinset.val := by
  constructor
  · simpa only [shape, Multiset.card_map, Multiset.card_replicate, Finset.card_def] using congrArg Multiset.card hm
  · apply Multiset.ext.mpr
    intro x
    rw [Multiset.count_nsmul]
    by_cases hx : x ∈ m.val
    · have hmem : m.val.count x ∈ shape m := by
        exact Multiset.mem_map.mpr ⟨x, Multiset.mem_toFinset.mpr hx, rfl⟩
      rw [hm, Multiset.mem_replicate] at hmem
      rw [hmem.2, Multiset.count_eq_one_of_mem m.val.toFinset.nodup
        (Multiset.mem_toFinset.mpr hx), Nat.mul_one]
    · have hx' : x ∉ m.val.toFinset.val := fun h => hx (Multiset.mem_toFinset.mp h)
      rw [Multiset.count_eq_zero_of_notMem hx, Multiset.count_eq_zero_of_notMem hx', Nat.mul_zero]

private def repeatedSupport {k l r : ℕ} (s : Finset α) (hs : s.card = l) (h : k*l = r) :
    Sym α r :=
  Sym.mk (k • s.val) (by rw [Multiset.card_nsmul, ← Finset.card_def, hs, h])

private theorem shape_repeatedSupport {k l r : ℕ} (s : Finset α) (hs : s.card = l)
    (h : k*l=r) (hk : k ≠ 0) :
    shape (repeatedSupport s hs h) = Multiset.replicate l k := by
  change (k • s.val).toFinset.val.map (fun a => (k • s.val).count a) = _
  rw [support_nsmul s.val hk, Finset.val_toFinset, ← hs, Finset.card_def, ← Multiset.map_const]
  apply Multiset.map_congr rfl
  intro a ha
  rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem s.nodup ha, Nat.mul_one]
  rfl

variable (n : ℕ) [NeZero n]

theorem colorClass_multiplicity (q : Sym (ZMod n) 5) :
    multiplicity (colorClass n) q = 1 := by
  rw [multiplicity, card_eq_one_iff_existsUnique]
  obtain ⟨m, hm, hu⟩ := colorClass_unique_extension n q
  exact ⟨m, mem_filter.mpr ⟨hm.1, hm.2⟩, fun x hx =>
    hu x ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2⟩⟩

theorem colorClass_isCover : IsCover (colorClass n) :=
  fun q => by rw [colorClass_multiplicity n q]; decide

theorem colorClass_surplus (q : Sym (ZMod n) 5) : surplus (colorClass n) q = 0 := by
  rw [surplus, colorClass_multiplicity n q]

abbrev ColoredSextics (s : Multiset ℕ) :=
  {m : Sym (ZMod n) 6 // m ∈ colorClass n ∧ shape m = s}

theorem typeCount_colorClass_eq_card (s : Multiset ℕ) :
    typeCount (colorClass n) s = Nat.card (ColoredSextics n s) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply congrArg Finset.card
  ext m
  simp only [mem_filter, mem_univ, true_and]

/-- The color-one monomials of a uniform multiplicity type are the supports
of the required size and weighted sum. -/
@[no_expose] noncomputable def color_uniform_equiv {k l : ℕ} (h : k*l=6) (hk : k ≠ 0) :
    ColoredSextics n (Multiset.replicate l k) ≃ UniformSupports n k l where
  toFun m := by
    obtain ⟨hs, hm⟩ := uniform_shape_support m.property.2
    refine ⟨m.val.val.toFinset, hs, ?_⟩
    have hc := (mem_colorClass n).mp m.property.1
    change m.val.val.sum = 1 at hc
    rw [hm, Multiset.sum_nsmul, nsmul_eq_mul] at hc
    simpa only [Finset.sum_eq_multiset_sum, Multiset.map_id'] using hc
  invFun s := by
    let m := repeatedSupport s.val s.property.1 h
    refine ⟨m, (mem_colorClass n).mpr ?_, shape_repeatedSupport _ _ _ hk⟩
    change (k • s.val.val).sum = 1
    rw [Multiset.sum_nsmul, nsmul_eq_mul]
    simpa only [Finset.sum_eq_multiset_sum, Multiset.map_id'] using s.property.2
  left_inv m := by
    apply Subtype.ext
    apply Sym.ext
    exact (uniform_shape_support m.property.2).2.symm
  right_inv s := by
    apply Subtype.ext
    change (k • s.val.val).toFinset = s.val
    rw [support_nsmul s.val.val hk, Finset.val_toFinset]

theorem typeCount_color_uniform {k l : ℕ} (h : k*l=6) (hk : k ≠ 0) :
    typeCount (colorClass n) (Multiset.replicate l k) = Nat.card (UniformSupports n k l) :=
  (typeCount_colorClass_eq_card n _).trans (Nat.card_congr (color_uniform_equiv n h hk))

private def make42 {β : Type*} (i j : β) : Sym β 6 :=
  Sym.mk (Multiset.replicate 4 i + Multiset.replicate 2 j) (by simp)

private theorem make42_support (i j : α) :
    (make42 i j).val.toFinset = {i,j} := by
  ext a
  simp [make42]

private theorem count_make42 (i j a : α) :
    (make42 i j).val.count a = (if i=a then 4 else 0) + (if j=a then 2 else 0) := by
  change (Multiset.replicate 4 i + Multiset.replicate 2 j).count a = _
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]

private theorem make42_shape {i j : α} (hne : i ≠ j) :
    shape (make42 i j) = ({4,2} : Multiset ℕ) := by
  rw [shape, make42_support]
  have he : ({i,j} : Finset α).val = ({i,j} : Multiset α) :=
    Finset.insert_val_of_notMem (s := {j}) (by simpa using hne)
  rw [he]
  change (make42 i j).val.count i ::ₘ {(make42 i j).val.count j} =
    (4 ::ₘ {2} : Multiset ℕ)
  rw [count_make42, count_make42]
  simp [hne, Ne.symm hne]

private theorem shape42_exists (m : Sym α 6) (hm : shape m = ({4,2} : Multiset ℕ)) :
    ∃ i j : α, i ≠ j ∧ m = make42 i j := by
  have hi' : 4 ∈ shape m := by simp [hm]
  have hj' : 2 ∈ shape m := by simp [hm]
  obtain ⟨i,hi,hci⟩ := Multiset.mem_map.mp hi'
  obtain ⟨j,hj,hcj⟩ := Multiset.mem_map.mp hj'
  have hne : i ≠ j := by
    intro he
    subst j
    omega
  have hcard : m.val.toFinset.card = 2 := by
    have h : ({4,2} : Multiset ℕ).card = 2 := by decide
    simpa only [shape, Multiset.card_map, h, Finset.card_def] using congrArg Multiset.card hm
  have hsup : ({i,j} : Finset α) = m.val.toFinset := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (by exact hi) (singleton_subset_iff.mpr (by exact hj))
    · simpa [hne] using hcard.le
  refine ⟨i,j,hne,Sym.ext (Multiset.ext.mpr fun a => ?_)⟩
  change m.val.count a = (make42 i j).val.count a
  rw [count_make42]
  by_cases h1 : i = a
  · subst a
    rw [hci, ite_eq_left rfl, ite_eq_right (Ne.symm hne), Nat.add_zero]
  · by_cases h2 : j = a
    · subst a
      rw [hcj, ite_eq_right hne, ite_eq_left rfl, Nat.zero_add]
    · have ha : a ∉ m.val := by
        intro ha
        have hh : a ∈ m.val.toFinset := Multiset.mem_toFinset.mpr ha
        rw [← hsup] at hh
        simp [Ne.symm h1,Ne.symm h2] at hh
      rw [Multiset.count_eq_zero_of_notMem ha, ite_eq_right h1, ite_eq_right h2]

private theorem make42_injective {i j i' j' : α} (hne : i ≠ j)
    (he : make42 i j = make42 i' j') : i = i' ∧ j = j' := by
  have hcount (a : α) : (make42 i j).val.count a = (make42 i' j').val.count a :=
    congrArg (fun m : Sym α 6 => m.val.count a) he
  have h1 : i = i' := by
    by_contra! hf
    have hh := hcount i
    rw [count_make42, count_make42, ite_eq_left rfl, ite_eq_right (Ne.symm hne),
      ite_eq_right (Ne.symm hf)] at hh
    split at hh <;> omega
  subst i'
  refine ⟨rfl, ?_⟩
  by_contra! hf
  have hh := hcount j
  rw [count_make42, count_make42, ite_eq_right hne, ite_eq_left rfl,
    ite_eq_right (Ne.symm hf)] at hh
  omega

omit [NeZero n] in
private theorem make42_color (i j : ZMod n) :
    color (make42 i j) = 4*i+2*j := by
  simp only [color, make42, Sym.coe_mk, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul]
  rfl

/-- Type 42 color-one sextics correspond to ordered pairs, with the position
of the exponent four distinguished. -/
@[no_expose] noncomputable def color42_equiv :
    ColoredSextics n ({4,2} : Multiset ℕ) ≃ Ordered42 n :=
  (Equiv.ofBijective (fun p : Ordered42 n =>
    (⟨make42 p.val.1 p.val.2,
      (mem_colorClass n).mpr ((make42_color n _ _).trans p.property.2),
      make42_shape p.property.1⟩ : ColoredSextics n ({4,2} : Multiset ℕ))) (by
    constructor
    · intro p q he
      obtain ⟨h1,h2⟩ := make42_injective p.property.1 (congrArg Subtype.val he)
      exact Subtype.ext (Prod.ext h1 h2)
    · intro m
      obtain ⟨i,j,hne,hm⟩ := shape42_exists m.val m.property.2
      have hc := (mem_colorClass n).mp m.property.1
      rw [hm, make42_color] at hc
      exact ⟨⟨(i,j),hne,hc⟩,Subtype.ext hm.symm⟩)).symm

theorem typeCount_color_42_card :
    typeCount (colorClass n) ({4,2} : Multiset ℕ) = Nat.card (Ordered42 n) :=
  (typeCount_colorClass_eq_card n _).trans (Nat.card_congr (color42_equiv n))

theorem typeCount_color_222_card :
    typeCount (colorClass n) ({2,2,2} : Multiset ℕ) = Nat.card (UniformSupports n 2 3) :=
  typeCount_color_uniform n (k := 2) (l := 3) (by decide) (by decide)

theorem typeCount_color_33_card :
    typeCount (colorClass n) ({3,3} : Multiset ℕ) = Nat.card (UniformSupports n 3 2) :=
  typeCount_color_uniform n (k := 3) (l := 2) (by decide) (by decide)

theorem typeCount_color_six_card :
    typeCount (colorClass n) ({6} : Multiset ℕ) = Nat.card (UniformSupports n 6 1) :=
  typeCount_color_uniform n (k := 6) (l := 1) (by decide) (by decide)

#print axioms typeCount_color_42_card
#print axioms typeCount_color_222_card

end KiwiLean.Audit2_3
