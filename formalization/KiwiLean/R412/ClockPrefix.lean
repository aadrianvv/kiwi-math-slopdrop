import KiwiLean.R412.GlobalSmallBall

/-!
# R412: the causal nature of the level update

Changing any future partitions or later colors does not affect a
previously chosen prefix, the level computed there, or any of its
realized probes. This makes the induction constructing the history
a forward construction with no circular dependence.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump

variable {X I : Type*} {M N m j : ℕ}

namespace Tower

variable {T S : Tower X M}

structure Agrees (T S : Tower X M) (j : ℕ) : Prop where
  z : T.fallback = S.fallback
  c : ∀ i ≤ j, T.color i = S.color i
  p : ∀ i ≤ j, T.padded i = S.padded i

namespace Agrees
variable (h : T.Agrees S j)
include h

theorem select_eq {i : ℕ} (hi : i ≤ j) (x : X) : T.select i x = S.select i x := by
  rw [select,select,h.p i hi,h.c i hi]

variable [Fintype X]

theorem cells_eq {i : ℕ} (hi : i ≤ j) : T.cells i = S.cells i := by
  funext t
  rw [cells,cells,h.c i hi]

theorem seed_eq {i : ℕ} (hi : i ≤ j) (t : Cell X M) : T.seed i t = S.seed i t := by
  rw [seed,seed,h.z,h.cells_eq hi]

theorem ancestor_eq (t : Cell X M) {i : ℕ} (hi : i ≤ j) :
    T.ancestor j t i = S.ancestor j t i := by
  induction hi using Nat.decreasingInduction with
  | self => rw [ancestor_top,ancestor_top]
  | of_succ i hi ih =>
    rw [ancestor_step _ _ hi,ancestor_step S _ hi,ih,h.seed_eq hi,h.select_eq hi.le]

theorem centres_eq (t : Cell X M) (x : X) : T.centres j t x = S.centres j t x := by
  funext i
  rw [centres,centres]
  split
  · next hi => rw [h.ancestor_eq t hi,h.seed_eq hi]
  · rfl

end Agrees

end Tower

namespace Clock

variable [Fintype X] [DecidableEq X] (C : Clock X I M N m) {W U : History X M}

theorem level_eq (ht : W.tower.Agrees U.tower j) (hp : W.previous j = U.previous j) :
    C.level W j = C.level U j := by
  have he : (fun t => W.tower.centres j t W.tower.fallback) =
      fun t => U.tower.centres j t U.tower.fallback := by
    funext t
    rw [ht.z,ht.centres_eq]
  unfold level
  rw [ht.cells_eq le_rfl,hp]
  congr 1
  funext t
  exact congrArg (fun c => C.data.path c j) (congrFun he t)

def update (W : History X M) (j : ℕ) (c : Colors X (Cell X M) M) :=
  {W with colors := Function.update W.colors j c}

def append (W : History X M) (j : ℕ) (D : PseudoMetricSpace X)
    (q : Fin M → X → X) (p : X → Fin M) : History X M :=
  {W with
    tower := {W.tower with color := Function.update W.tower.color (j+1) q,
                           padded := Function.update W.tower.padded (j+1) p}
    previous := Function.update W.previous (j+1) D}

omit [Fintype X] [DecidableEq X] in
theorem append_agrees (W : History X M) (j : ℕ) (D : PseudoMetricSpace X)
    (q : Fin M → X → X) (p : X → Fin M) {i : ℕ} (hi : i ≤ j) :
    (append W j D q p).tower.Agrees W.tower i := by
  refine ⟨rfl,?_,?_⟩ <;> intro k hk <;> exact Function.update_of_ne (by omega : k ≠ j+1) _ _

omit [Fintype X] [DecidableEq X] in
theorem append_previous (W : History X M) (j : ℕ) (D : PseudoMetricSpace X)
    (q : Fin M → X → X) (p : X → Fin M) {i : ℕ} (hi : i ≤ j) :
    (append W j D q p).previous i = W.previous i :=
  Function.update_of_ne (by omega : i ≠ j+1) _ _

theorem append_delta (W : History X M) (j : ℕ) (D : PseudoMetricSpace X)
    (q : Fin M → X → X) (p : X → Fin M) {i : ℕ} (hi : i ≤ j) :
    C.delta (append W j D q p) i = C.delta W i := by
  unfold delta
  rw [C.level_eq (append_agrees W j D q p hi) (append_previous W j D q p hi)]
  rfl

end Clock

end KiwiLean.R412.Bump
