import KiwiLean.R412.BoundaryBins

/-!
# R412: actual course construction

The grid has no empty groups. Optional boundary singletons remain
in the first and last groups, so moving within a group cannot change
the attachment of a junction to its incident courses.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Course.Ends

variable {X : Type*} {S : Finset X} {p : X → ℝ} (P : Ends S p) (U : ℝ)
  {x : X} {i : ℕ}

abbrev course := grouped S (P.key U) p

theorem member : x ∈ (P.course U).order ↔ x ∈ S := mem_grouped S (P.key U) p x

theorem nodup : (P.course U).order.Nodup := grouped_nodup S (P.key U) p

theorem occupied (h : i < (P.course U).n) :
    ∃ x, (P.course U).atGroup i x :=
  ⟨_,h,List.head_mem ((P.course U).filled i h)⟩

theorem inside (h : (P.course U).atGroup i x) (hi : 0 < i)
    (hj : i+1 < (P.course U).n) :
    rank S (P.key U) i = index (p := p) U x + 1 := by
  obtain ⟨y,hy⟩ := P.occupied U (show 0 < (P.course U).n by omega)
  obtain ⟨z,hz⟩ := P.occupied U hj
  rw [← (at_grouped S (P.key U) p h).2]
  apply P.interior
  · exact lt_of_le_of_lt (Nat.zero_le _) (group_key_lt S (P.key U) p hy h hi)
  exact (group_key_lt S (P.key U) p h hz (Nat.lt_succ_self _)).trans_le
    (P.max_key U (at_grouped S (P.key U) p hz).1)

theorem left_boundary (hx : x ∈ S) (hl : P.left x) :
    0 < (P.course U).n ∧ (P.course U).group 0 = [x] := by
  obtain ⟨i,hi⟩ := (P.course U).mem_order.mp ((P.member U).mpr hx)
  have he := (P.lower U).mpr hl
  have hh : i = 0 := by
    by_contra hn
    obtain ⟨_,hy⟩ := P.occupied U (show 0 < (P.course U).n from
      (Nat.pos_of_ne_zero hn).trans hi.1)
    have hu := group_key_lt S (P.key U) p hy hi (Nat.pos_of_ne_zero hn)
    omega
  subst i
  exact ⟨hi.1,group_singular S (P.key U) p hi fun _ hy h =>
    P.unique_left _ hy ((P.lower U).mp (h.trans he)) _ hx hl⟩

theorem right_boundary (hx : x ∈ S) (hr : P.right x) :
    ∃ i, i+1 = (P.course U).n ∧ (P.course U).group i = [x] := by
  obtain ⟨i,hi⟩ := (P.course U).mem_order.mp ((P.member U).mpr hx)
  have he := (P.upper U hx).mpr hr
  have hh : i+1 = (P.course U).n := by
    apply Nat.le_antisymm hi.1
    apply Nat.le_of_not_gt
    intro hn
    obtain ⟨_,hy⟩ := P.occupied U hn
    have hu := group_key_lt S (P.key U) p hi hy (Nat.lt_succ_self _)
    exact hu.not_ge ((P.max_key U (at_grouped S (P.key U) p hy).1).trans_eq he.symm)
  exact ⟨i,hh,group_singular S (P.key U) p hi fun _ hy h =>
    P.unique_right _ hy ((P.upper U hy).mp (h.trans he)) _ hx hr⟩

def binned (hU : 0 < U) (hn : ∀ x ∈ S, 0 ≤ p x) : (P.course U).Binned U where
  bin i := rank S (P.key U) i - 1
  order _ _ _ _ hx hy h := P.monotone hU hn (at_grouped _ _ _ hx).1
    (at_grouped _ _ _ hy).1 (group_key_lt _ _ _ hx hy h)
  width _ _ _ hx hy := P.width hU hn (at_grouped _ _ _ hx).1
    (at_grouped _ _ _ hy).1 ((at_grouped _ _ _ hx).2.trans (at_grouped _ _ _ hy).2.symm)
  indices i j hi hij hj := by
    have hu := rank_lt S (P.key U) (show j < (P.course U).n by omega) hij
    have hv := rank_lt S (P.key U) (show i < (P.course U).n by omega) hi
    omega
  grid _ _ hx hi hj := by
    rw [P.inside U hx hi hj,Nat.add_sub_cancel]
    exact interval hU hn (at_grouped _ _ _ hx).1

end KiwiLean.R412.Routing.Course.Ends
