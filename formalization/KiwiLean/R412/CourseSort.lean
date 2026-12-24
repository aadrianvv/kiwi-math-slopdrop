import KiwiLean.R412.BinTraversal
import Mathlib.Data.Finset.Sort

/-!
# R412: the occupied groups of one course

Index the nonempty levels of any natural-number key in increasing
order. Every label occurs exactly once, including when several
vertices tie or the set of occupied groups is empty.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Course

variable {X : Type*} (S : Finset X) (k : X → ℕ) (p : X → ℝ)

def rank (i : ℕ) : ℕ :=
  if hi : i < (S.image k).card then (S.image k).orderEmbOfFin rfl ⟨i,hi⟩ else 0

def members (i : ℕ) := (S.filter fun x => k x = rank S k i).toList

theorem mem_members (x : X) (i : ℕ) : x ∈ members S k i ↔ x ∈ S ∧ k x = rank S k i := by
  simp [members]

theorem rank_lt {i j : ℕ} (hj : j < (S.image k).card) (h : i < j) :
    rank S k i < rank S k j := by
  rw [rank,rank,dite_eq_left (h.trans hj),dite_eq_left hj]
  exact ((S.image k).orderEmbOfFin rfl).strictMono (show (⟨i,h.trans hj⟩ : Fin _) < ⟨j,hj⟩ from h)

theorem has_rank {x : X} (hx : x ∈ S) : ∃ i < (S.image k).card, k x = rank S k i := by
  have hh : k x ∈ Set.range ((S.image k).orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]
    exact mem_image_of_mem k hx
  obtain ⟨i,hi⟩ := hh
  exact ⟨i.val,i.isLt,by rw [rank,dite_eq_left i.isLt]; exact hi.symm⟩

def grouped : Course X where
  n := (S.image k).card
  group := members S k
  filled i hi := by
    have hh : rank S k i ∈ S.image k := by
      rw [rank,dite_eq_left hi]
      exact orderEmbOfFin_mem _ _ _
    obtain ⟨x,hx,hk⟩ := mem_image.mp hh
    exact List.ne_nil_of_mem ((mem_members _ _ _ _).mpr ⟨hx,hk⟩)
  pos := p

theorem at_grouped {i : ℕ} {x : X} (h : (grouped S k p).atGroup i x) :
    x ∈ S ∧ k x = rank S k i := (mem_members _ _ _ _).mp h.2

theorem mem_grouped (x : X) : x ∈ (grouped S k p).order ↔ x ∈ S := by
  rw [mem_order]
  constructor
  · rintro ⟨i,h⟩
    exact (at_grouped S k p h).1
  intro hx
  obtain ⟨i,hi,hk⟩ := has_rank S k hx
  exact ⟨i,hi,(mem_members _ _ _ _).mpr ⟨hx,hk⟩⟩

theorem grouped_nodup : (grouped S k p).order.Nodup := by
  rw [order,List.nodup_flatten,List.pairwise_map]
  constructor
  · intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    exact nodup_toList _
  refine List.pairwise_lt_range.imp_of_mem ?_
  intro i j _ hj hij x hx hy
  have hu := (mem_members S k x i).mp hx
  have hv := (mem_members S k x j).mp hy
  exact (rank_lt S k (List.mem_range.mp hj) hij).ne (hu.2.symm.trans hv.2)

theorem group_key_lt {i j : ℕ} {x y : X} (hx : (grouped S k p).atGroup i x)
    (hy : (grouped S k p).atGroup j y) (h : i < j) : k x < k y := by
  rw [(at_grouped S k p hx).2,(at_grouped S k p hy).2]
  exact rank_lt S k hy.1 h

theorem group_singular {i : ℕ} {x : X} (hx : (grouped S k p).atGroup i x)
    (h : ∀ y ∈ S, k y = k x → y = x) : (grouped S k p).group i = [x] := by
  have he : S.filter (fun y => k y = rank S k i) = {x} := by
    ext y
    rw [mem_filter,mem_singleton,← (at_grouped S k p hx).2]
    exact ⟨fun h' => h y h'.1 h'.2,by rintro rfl; exact ⟨(at_grouped S k p hx).1,rfl⟩⟩
  change members S k i = _
  rw [members,he,toList_singleton]

end KiwiLean.R412.Routing.Course
