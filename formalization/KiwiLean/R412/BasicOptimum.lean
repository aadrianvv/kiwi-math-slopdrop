import KiwiLean.R412.BasicLP

/-!
# R412: the basic linear minimizer exists

Basic points inject into the finite family of tight row sets. The
direction argument then shows that minimizing on this finite family
works for every rational objective. This existence argument does
not estimate the running time of any implementation of LP.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.System

variable {ι : Type*} [Fintype ι] {m : ℕ} {P : System ι m} {x y : Point m}

theorem basic.unique (hx : P.basic x) (h : P.active x ⊆ P.active y) : x = y := by
  apply sub_eq_zero.mp
  apply hx
  intro i hi
  have he : dot (P.row i) (x-y) = dot (P.row i) x - dot (P.row i) y := by
    simp [dot,mul_sub,sum_sub_distrib]
  rw [he,active_eq.mp hi,active_eq.mp (h hi),sub_self]

theorem basic_family (P : System ι m) :
    ∃ B : Finset (Point m), ∀ x, x ∈ B ↔ P.feasible x ∧ P.basic x := by
  have hh (T : Finset ι) : ∃ y : Point m, ∀ x, P.basic x → P.active x = T → x = y := by
    by_cases h : ∃ y, P.basic y ∧ P.active y = T
    · obtain ⟨y,_,hy⟩ := h
      exact ⟨y,fun _ hx he => hx.unique (he.trans hy.symm).subset⟩
    · exact ⟨0,fun _ hx he => (h ⟨_,hx,he⟩).elim⟩
  choose f hf using hh
  refine ⟨(univ.image f).filter (fun x => P.feasible x ∧ P.basic x),fun x => ?_⟩
  exact mem_filter.trans (and_iff_right_of_imp fun h =>
    mem_image.mpr ⟨P.active x,mem_univ _,(hf _ x h.2 rfl).symm⟩)

theorem box.basic_optimum (hb : P.box) (hx : P.feasible x) (c : Point m) :
    ∃ y, P.feasible y ∧ P.basic y ∧ ∀ z, P.feasible z → dot c y ≤ dot c z := by
  obtain ⟨B,hB⟩ := P.basic_family
  obtain ⟨u,hu,hu',_⟩ := hb.improve hx c
  obtain ⟨v,hv,he⟩ := B.exists_min_image (dot c) ⟨u,(hB u).mpr ⟨hu,hu'⟩⟩
  refine ⟨v,((hB v).mp hv).1,((hB v).mp hv).2,fun z hz => ?_⟩
  obtain ⟨w,hw,hw',hd⟩ := hb.improve hz c
  exact (he _ ((hB w).mpr ⟨hw,hw'⟩)).trans hd

theorem box.basic_oracle (hb : P.box) (hx : P.feasible x) :
    ∃ lp, LinearOracle P.feasible lp ∧ ∀ c, P.basic (lp c) := by
  choose lp h using hb.basic_optimum hx
  exact ⟨lp,⟨hb,fun _ _ _ hu hv ht ht' => hu.move hv ht ht',
    fun c => (h c).1,fun c => (h c).2.2⟩,fun c => (h c).2.1⟩

end KiwiLean.R412.Adaptive.System
