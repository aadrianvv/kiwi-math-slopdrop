import KiwiLean.R412.TourOrder

/-!
# R412 §8: concatenated bin orders on a host edge

The orders include any boundary junctions as singleton groups. The
final edge is subdivided by the flattened list, including in the case
of a temporary edge of length zero. A filled strip needs no restriction
on tie-breaking inside one group.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

variable {X : Type*}

structure Course (X : Type*) where
  n : ℕ
  group : ℕ → List X
  filled : ∀ i < n, group i ≠ []
  pos : X → ℝ

namespace Course

variable (C : Course X) {i j : ℕ} {x y : X}

def order : List X := ((List.range C.n).map C.group).flatten

def atGroup (i : ℕ) (x : X) := i < C.n ∧ x ∈ C.group i

theorem mem_order : x ∈ C.order ↔ ∃ i, C.atGroup i x := by
  simp [order,List.mem_flatten,atGroup]

theorem group_infix (hi : i < C.n) : C.group i <:+: C.order := by
  obtain ⟨s,t,hh⟩ := List.mem_iff_append.mp (List.mem_range.mpr hi)
  have he : [i] <:+: List.range C.n := ⟨s,t,by simp [hh]⟩
  simpa [order] using (he.map C.group).flatten

theorem consecutive (hi : i+1 < C.n) : C.group i ++ C.group (i+1) <:+: C.order := by
  have hr : [i,i+1] <:+: List.range (i+2) := by
    rw [List.range_succ,List.range_succ,List.append_assoc]
    exact List.infix_append_right
  have he : List.range (i+2) <:+: List.range C.n := by
    have hh := Nat.add_sub_of_le (show i+2 ≤ C.n from hi)
    have ht := List.range_add (n := i+2) (m := C.n-(i+2))
    rw [hh] at ht
    rw [ht]
    exact List.infix_append_left
  simpa [order] using ((hr.trans he).map C.group).flatten

theorem boundary (hi : i+1 < C.n) :
    ∃ x y, C.atGroup i x ∧ C.atGroup (i+1) y ∧ [x,y] <:+: C.order := by
  have hl := C.filled i (by omega)
  have hr := C.filled (i+1) hi
  refine ⟨_,_,⟨by omega,List.getLast_mem hl⟩,⟨hi,List.head_mem hr⟩,
    List.IsInfix.trans ?_ (C.consecutive hi)⟩
  refine ⟨(C.group i).dropLast,(C.group (i+1)).tail,?_⟩
  rw [List.append_assoc]
  change (C.group i).dropLast ++ ([(C.group i).getLast hl] ++
    ((C.group (i+1)).head hr :: (C.group (i+1)).tail)) = _
  rw [← List.append_assoc,List.dropLast_append_getLast hl,List.cons_head_tail hr]

variable {H : Net X} {G : SimpleGraph X} {K T : ℝ}

/-- Bins cost K each, inter-bin gaps cost T each. -/
theorem through (hi : Installed H G C.order)
    (htour : ∀ i < C.n, variation G (C.group i) ≤ K)
    (hgap : ∀ i x y, C.atGroup i x → C.atGroup (i+1) y → gd G x y ≤ T)
    (hx : C.atGroup i x) (hy : C.atGroup j y) (hij : i ≤ j) :
    Within H x y (K + ((j-i : ℕ) : ℝ)*(T+K)) := by
  induction j, hij using Nat.le_induction generalizing y with
  | base =>
    simpa using ((hi.restrict (C.group_infix hx.1)).connect hx.2 hy.2).mono (htour i hx.1)
  | succ j hle ih =>
    obtain ⟨u,v,hu,hv,huv⟩ := C.boundary hy.1
    have h₀ := ih hu
    have h₁ : Within H u v T := ⟨_,.step (hi _ _ huv),hgap j u v hu hv⟩
    have h₂ := ((hi.restrict (C.group_infix hy.1)).connect hv.2 hy.2).mono (htour _ hy.1)
    refine (h₀.add (h₁.add h₂)).mono ?_
    rw [Nat.succ_sub hle,Nat.cast_succ,add_mul,one_mul,add_assoc]

end Course
end KiwiLean.R412.Routing
