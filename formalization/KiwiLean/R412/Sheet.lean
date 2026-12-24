import KiwiLean.R412.LinkMatrix
import KiwiLean.R412.HostPack

/-!
# R412: the simultaneous sparse base matrix

One chart table, one system of labels and one set of rulers are
shared across all levels. Distances occupy the same columns in the
ruler block and the coupling rows. No consistency or bit-bound
predicate on a preassembled matrix is needed.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive
open Threshold

structure Sheet (X I B L E : Type*) (N : ℕ) where
  graph : SimpleGraph X
  atlas : Atlas X B L
  parts : X → X → Route L → Parts X E
  D : ℝ
  steps : E → ℕ
  ruler : ∀ e, Ruler X (steps e) D
  support : E → Finset X
  labels : Family I X
  z : I → X
  den : ℕ
  uniform : Uniform labels den
  scale : ℕ → ℚ
  K : ℚ

namespace Sheet

variable {X I B L E : Type*} {N m b : ℕ} (S : Sheet X I B L E N)

abbrev Columns :=
  PackIndex X I N ⊕ Fin (N+1) × (Σ e, RulerIndex X I (S.steps e))

abbrev Rows :=
  Tests.Blocks I X N m ⊕ Fin (N+1) × ((Σ e, RulerRows X I (S.steps e)) ⊕ (X × X × Option L))

variable (J : S.Columns ↪ Fin m)

def base : PackIndex X I N ↪ Fin m :=
  ⟨fun i => J (.inl i),fun _ _ h => Sum.inl.inj (J.injective h)⟩

abbrev coor := Pack.coor (S.base J)

def axes (j : Fin (N+1)) (e : E) (i : RulerIndex X I (S.steps e)) :=
  J (.inr (j,⟨e,i⟩))

def atLevel (j : Fin (N+1)) : Tests (Σ e, RulerRows X I (S.steps e)) m :=
  fun i => (S.ruler i.1).equations (S.axes J j i.1) (S.labels.onSupport (S.support i.1))
    S.den (S.scale j) S.K i.2

def baseTests := Tests.blocks S.graph S.labels S.z (S.coor J) (Pack.slots (S.base J))
  S.scale S.K S.den

def linkTests (j : Fin (N+1)) := Tests.links S.atlas S.parts ((S.coor J).base j)
  (fun e => Ruler.dis (S.axes J j e))

def tests : Tests (S.Rows (m := m)) m :=
  (S.baseTests J).merge (Tests.each fun j => (S.atLevel J j).merge (S.linkTests J j))

abbrev matrix := (S.tests J).matrix

theorem boxed : (S.matrix J).box := by
  intro y hy
  rw [matrix,← Tests.rat_matrix,tests,Tests.holds_merge] at hy
  exact Tests.boxed S.graph S.z (S.coor J) (Pack.slots (S.base J)) S.scale S.K y
    (((S.baseTests J).rat_matrix y).mp hy.1)

theorem short (ha : S.labels.labels.card ≤ 2^b) (hL : S.den ≤ 2^b)
    (hK : Short b S.K) (hs : ∀ j ≤ N, Short b (S.scale j))
    (hl : ∀ x y o, S.atlas.path x y (localRoute o) →
      (S.parts x y (localRoute o)).n+1 ≤ 2^b) :
    (S.matrix J).bits (Tests.blockBits b) := by
  apply Tests.bits
  rw [tests]
  apply Tests.ShortRows.merge (Tests.short_blocks _ _ _ _ ha hL hK hs)
  apply Tests.short_each
  intro j
  apply Tests.ShortRows.merge
  · rintro ⟨e,i⟩
    exact (S.ruler e).short_equations (S.axes J j e)
      (M := S.labels.onSupport (S.support e)) ha hL (hs j (Nat.le_of_lt_succ j.isLt)) hK i
  · exact Tests.short_links _ _ _ _ (fun x y o h =>
      (hl x y o h).trans (pow_le_pow_right₀ (by norm_num) (by unfold Tests.blockBits; omega)))

theorem support_uniform (e : E) : Uniform (S.labels.onSupport (S.support e)) S.den :=
  ⟨S.uniform.pos,S.uniform.mass_eq⟩

structure Valid (w : Fin m → ℝ) : Prop where
  main : (S.coor J).BaseRows w S.graph S.labels S.z N (fun j => (S.scale j:ℝ)) S.K
  directions : ∀ j e, (S.ruler e).Legal (S.labels.onSupport (S.support e))
    (Ruler.distAt (S.axes J j e) w) (Ruler.scalarAt (S.axes J j e) w) (S.scale j) S.K
  coupled : ∀ j : Fin (N+1), Coupled S.atlas S.parts ((S.coor J).σ w j)
    (fun e => Ruler.distAt (S.axes J j e) w)

theorem valid (w : Fin m → ℝ) (hw : (S.tests J).Holds w) : S.Valid J w := by
  rw [tests,Tests.holds_merge,Tests.holds_each] at hw
  have hh (j : Fin (N+1)) := (Tests.holds_merge _ _ _).mp (hw.2 j)
  refine ⟨Tests.sound _ _ _ _ _ _ S.uniform w hw.1,fun j e => ?_,fun j => ?_⟩
  · exact (((S.ruler e).holds_equations (S.axes J j e) (S.support_uniform e)
      _ _ _).mp (fun i => (hh j).1 ⟨e,i⟩)).1
  · exact (Tests.holds_links _ _ _ _ w).mp (hh j).2

theorem feasible {y : Point m} (hy : (S.matrix J).feasible y) :
    S.Valid J (fun i => (y i:ℝ)) :=
  S.valid J _ (((S.tests J).rat_matrix _).mpr hy)

end Sheet
end KiwiLean.R412.Adaptive
