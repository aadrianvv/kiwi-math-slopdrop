import KiwiLean.R412.OwnerBundle

/-!
# R412: the unmodified colours along the original intervals

An old short component has one colour. The other colours are
private to each long edge, even for loops or parallel edges.
At the exact position of a seam the left side owns the tie,
as required by the strict comparison in the measurement test.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}

variable {C : Type*} {S : Finset E} {J : ℝ} {R : H.Readout O p F D}

structure Shades (H : Diagram V E) (S : Finset E) (C : Type*) where
  paint : V → C
  tie : ∀ e ∈ S, paint (H.src e) = paint (H.dst e)

namespace Shades

variable (A : H.Shades S C) (M : ∀ l : Long S, R.Marks l.val J)

def links : Links C (Long S) where
  src l := A.paint (H.src l.val)
  dst l := A.paint (H.dst l.val)

def hue (l : Long S) (s : ℝ) : Tripling.Cluster C (Long S) :=
  if s ≤ R.pos ((M l).mark 0) then .inl (A.paint (H.src l.val)) else
  if s ≤ R.pos ((M l).mark 2) then .inr (l,false) else
  if s ≤ R.pos ((M l).mark 4) then .inr (l,true) else .inl (A.paint (H.dst l.val))

def label (e : E) (s : ℝ) : Tripling.Cluster C (Long S) :=
  if h : e ∈ S then .inl (A.paint (H.src e)) else A.hue M ⟨e,h⟩ s

theorem short {e : E} (he : e ∈ S) (s : ℝ) :
    A.label M e s = .inl (A.paint (H.src e)) := by simp [label,he]

theorem long (l : Long S) (s : ℝ) : A.label M l.val s = A.hue M l s := by
  simp [label,l.property]

theorem left (e : E) : A.label M e 0 = .inl (A.paint (H.src e)) := by
  by_cases h : e ∈ S
  · exact A.short M h _
  let l : Long S := ⟨e,h⟩
  exact (A.long M l _).trans (ite_eq_left ((M l).inside 0).1.le)

theorem right (e : E) : A.label M e (O.length e) = .inl (A.paint (H.dst e)) := by
  by_cases h : e ∈ S
  · rw [A.short M h,A.tie _ h]
  let l : Long S := ⟨e,h⟩
  refine (A.long M l _).trans ?_
  rw [hue,ite_eq_right ((M l).inside 0).2.not_ge,
    ite_eq_right ((M l).inside 2).2.not_ge,ite_eq_right ((M l).inside 4).2.not_ge]

theorem tip {u : V} {s : ℝ} (ht : H.Tip O.length e s u) :
    A.label M e s = .inl (A.paint u) := by
  rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact A.left M _
  exact A.right M _

theorem at_cut (l : Long S) (b : Bool) :
    A.label M l.val (R.pos ((M l).mark (Posts.cut b))) = .inr (l,b) := by
  have hm := (M l).mono
  rw [A.long,hue]
  cases b
  · rw [Posts.cut,ite_eq_right (hm (show (0:Fin 5) < 1 by decide)).not_ge,
      ite_eq_left (hm (show (1:Fin 5) < 2 by decide)).le]
  rw [Posts.cut,ite_eq_right (hm (show (0:Fin 5) < 3 by decide)).not_ge,
    ite_eq_right (hm (show (2:Fin 5) < 3 by decide)).not_ge,
    ite_eq_left (hm (show (3:Fin 5) < 4 by decide)).le]

theorem side (l : Long S) (k : Fin 3) (s : ℝ)
    (h₁ : ∀ j < Posts.throat k, R.pos ((M l).mark j) < s)
    (h₂ : ∀ j > Posts.throat k, s < R.pos ((M l).mark j)) :
    A.label M l.val s = Tripling.side A.links (l,k)
      (decide (R.pos ((M l).mark (Posts.throat k)) < s)) := by
  rw [A.long,hue]
  fin_cases k
  · change _ = Tripling.side A.links (l,0) (decide (R.pos ((M l).mark 0) < s))
    rw [ite_eq_left (h₂ 2 (by decide)).le]
    rcases le_or_gt s (R.pos ((M l).mark 0)) with h|h
    · rw [ite_eq_left h,decide_eq_false h.not_gt]; rfl
    rw [ite_eq_right h.not_ge,decide_eq_true h]; rfl
  · change _ = Tripling.side A.links (l,1) (decide (R.pos ((M l).mark 2) < s))
    rw [ite_eq_right (h₁ 0 (by decide)).not_ge,ite_eq_left (h₂ 4 (by decide)).le]
    rcases le_or_gt s (R.pos ((M l).mark 2)) with h|h
    · rw [ite_eq_left h,decide_eq_false h.not_gt]; rfl
    rw [ite_eq_right h.not_ge,decide_eq_true h]; rfl
  change _ = Tripling.side A.links (l,2) (decide (R.pos ((M l).mark 4) < s))
  rw [ite_eq_right (h₁ 0 (by decide)).not_ge,ite_eq_right (h₁ 2 (by decide)).not_ge]
  rcases le_or_gt s (R.pos ((M l).mark 4)) with h|h
  · rw [ite_eq_left h,decide_eq_false h.not_gt]; rfl
  rw [ite_eq_right h.not_ge,decide_eq_true h]; rfl

end Shades
end Diagram
end KiwiLean.R412.Routing
