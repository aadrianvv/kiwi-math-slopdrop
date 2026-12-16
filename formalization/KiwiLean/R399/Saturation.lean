import KiwiLean.R399.Damping
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# R399 §§3,5: the split charge

Refinement by a column increases the number of labels by at least the
number of parts crossed by that column. The same charge pays for closing
the static sample and for crossings in simultaneous maintenance.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399

variable {R C L L' : Type*}

theorem mem_mixedParts {row : R → C → Prop} {P : R → L} {parts : Finset L} {x : C} {c : L} :
    c ∈ mixedParts row P parts x ↔
      c ∈ parts ∧ ∃ u v, P u = c ∧ P v = c ∧ row u x ≠ row v x := mem_filter

variable [Fintype R]

theorem labels_trace (row : R → C → Prop) (A : Finset C) :
    labels (trace row A) = univ.image (trace row A) := by
  ext c
  simp [mem_labels]


theorem labels_le_of_refines {P : R → L} {Q : R → L'}
    (href : ∀ ⦃u v⦄, Q u = Q v → P u = P v) :
    (labels P).card ≤ (labels Q).card := by
  let pairs := univ.image fun u => (P u,Q u)
  have he : (pairs.image Prod.fst) = labels P := by unfold pairs; rw [image_image]; rfl
  rw [← he]
  refine card_image_le.trans (card_le_card_of_injOn Prod.snd ?_ ?_)
  · intro p hp
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    exact mem_image_of_mem Q (mem_univ u)
  · intro p hp q hq h
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    obtain ⟨v,_,rfl⟩ := mem_image.mp hq
    exact Prod.ext (href h) h

/-- Count each old label once, and once more if it is split by x. -/
theorem split_charge {row : R → C → Prop} {P : R → L} {Q : R → L'} {x : C}
    (href : ∀ ⦃u v⦄, Q u = Q v → P u = P v)
    (hx : ∀ ⦃u v⦄, Q u = Q v → row u x = row v x) :
    (labels P).card + (mixedParts row P (labels P) x).card ≤ (labels Q).card := by
  let pairs := univ.image fun u => (P u,Q u)
  have hcard : pairs.card ≤ (labels Q).card := by
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro p hp
      obtain ⟨u,_,rfl⟩ := mem_image.mp hp
      exact mem_image_of_mem Q (mem_univ u)
    · intro p hp q hq h
      obtain ⟨u,_,rfl⟩ := mem_image.mp hp
      obtain ⟨v,_,rfl⟩ := mem_image.mp hq
      exact Prod.ext (href h) h
  let mix := mixedParts row P (labels P) x
  have hsum : (∑ c ∈ labels P, (1 + if c ∈ mix then 1 else 0)) =
      (labels P).card + (mixedParts row P (labels P) x).card := by
    rw [sum_add_distrib,← card_filter]
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
    congr 1
    have hh : (labels P).filter (· ∈ mix) = mix := by
      ext c
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_mixedParts.mp h).1,h⟩⟩
    rw [hh]
  rw [← hsum]
  refine le_trans (b := ∑ c ∈ labels P, (pairs.filter fun p => p.1 = c).card)
    (sum_le_sum ?_) ?_
  · intro c hc
    have hm (u : R) (hu : P u = c) : (P u,Q u) ∈ pairs.filter fun p => p.1 = c :=
      mem_filter.mpr ⟨mem_image_of_mem (fun z => (P z,Q z)) (mem_univ u),hu⟩
    split
    · rename_i h
      obtain ⟨_,u,v,hu,hv,hd⟩ := mem_mixedParts.mp h
      exact one_lt_card.mpr ⟨_,hm u hu,_,hm v hv,fun he => hd (hx (congrArg Prod.snd he))⟩
    · obtain ⟨u,hu⟩ := mem_labels.mp hc
      exact one_le_card.mpr ⟨_,hm u hu⟩
  · rw [sum_card_fiberwise_eq_card_filter pairs (labels P) Prod.fst]
    exact (card_filter_le _ _).trans hcard

/-- Close a distinguishing sample inside X without losing its diameter
bound. Only the linear trace estimate is used; singleton labels would
also work, but are unnecessary. -/
theorem exists_saturated (row : R → C → Prop) {a q k : ℕ} (ha : 1 ≤ a)
    (ht : TraceBound row a) {X B : Finset C} (hB : B ⊆ X)
    (hsize : B.card*q ≤ X.card) (hpos : B.Nonempty)
    (hdiam : ∀ u v, Agree row B u v → (disagree row X u v).card ≤ 2*k^2) :
    ∃ U : Finset C, U ⊆ X ∧
      StaticClusters row X (trace row U) (univ.image (trace row U)) a k q := by
  let cost (U : Finset C) := (labels (trace row U)).card
  let good := X.powerset.filter fun U => B ⊆ U ∧ 2*a*U.card ≤ cost U + 2*a*B.card
  have hb : B ∈ good := mem_filter.mpr ⟨mem_powerset.mpr hB,Subset.rfl,Nat.le_add_left _ _⟩
  obtain ⟨U,hU,hmax⟩ := exists_max_image good card ⟨B,hb⟩
  obtain ⟨hUX,hBU,hcharge⟩ := mem_filter.mp hU
  have hu : U ⊆ X := mem_powerset.mp hUX
  have hub : cost U ≤ a*U.card := by
    unfold cost; rw [labels_trace]; exact ht _ (hpos.mono hBU)
  have hus : U.card ≤ 2*B.card := by
    apply Nat.le_of_mul_le_mul_left _ ha
    nlinarith
  refine ⟨U,hu,?_⟩
  rw [← labels_trace]
  refine ⟨fun u => mem_labels.mpr ⟨u,rfl⟩,?_,?_,?_⟩
  · change cost U*q ≤ _
    calc
      _ ≤ a*(2*B.card)*q := Nat.mul_le_mul_right q (hub.trans (Nat.mul_le_mul_left _ hus))
      _ = 2*a*(B.card*q) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hsize
  · intro u v huv
    exact hdiam u v fun x hx => (agree_iff_trace _).mpr huv x (hBU hx)
  · intro x hx
    by_contra! h
    have hxU : x ∉ U := by
      intro hx'
      obtain ⟨c,hc⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
      obtain ⟨_,u,v,hu',hv',h'⟩ := mem_mixedParts.mp hc
      exact h' ((agree_iff_trace _).mpr (hu'.trans hv'.symm) x hx')
    have hs : cost U + (mixedParts row (trace row U) (labels (trace row U)) x).card ≤
        cost (insert x U) := by
      apply split_charge
      · intro u v hh
        exact (agree_iff_trace _).mp fun y hy =>
          (agree_iff_trace _).mpr hh y (mem_insert_of_mem hy)
      · intro u v hh
        exact (agree_iff_trace _).mpr hh x (mem_insert_self _ _)
    have h' : cost U + 2*a ≤ cost (insert x U) := (Nat.add_le_add_left h.le _).trans hs
    have hg : insert x U ∈ good := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hu),
        hBU.trans (subset_insert _ _),?_⟩
      rw [card_insert_of_notMem hxU,Nat.mul_add,Nat.mul_one]
      omega
    have := hmax _ hg
    rw [card_insert_of_notMem hxU] at this
    omega

end KiwiLean.R399
